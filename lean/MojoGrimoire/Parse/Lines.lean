import MojoGrimoire.Parse.BuiltinNames
import MojoGrimoire.Parse.Expr
import MojoGrimoire.Parse.Patterns
import MojoGrimoire.Parse.WithForm

/-!
The pieces of a line of statements: how it ends, a docstring on a line of its
own, and the names and values that a declaration, an assignment or a `for`
binds together (`MojoGrimoire.Parse.stmt`).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- The statement that an expression on a line of its own stands for: a
call of `print` is a `print` statement, which inference makes a call when
a variable, a struct or a function of the program hides the standard
library's `print` (#176, #244). -/
def exprStmt : Expr → Stmt
  | .call "print" args => .print args
  | e => .expr e

/-- The keywords that start a compound statement in the compiler's
grammar (`parseStmt`), which must stand on a line of its own. -/
def compoundKeywords : List String :=
  ["if", "for", "while", "try", "with", "match", "guard", "enum", "union", "async", "def", "fn", "struct", "trait",
   "__extension", "class"]

/-- Fails, with the compiler's first error, when a compound statement
is next, where only a simple statement may stand: after a `;`, or on the
line of a block's `:`. -/
def ownLine : P Unit := do
  if let some (.ident k) ← peek then
    if compoundKeywords.contains k then fail s!"'{k}' statement must be on its own line"

/-- Whether a string literal alone on its line is next. -/
def atDocstring : P Bool := do
  match ← peek, ← peek2 with
  | some (.str _), some .newline => pure true
  | _, _ => pure false

/-- Whether nothing but the ends of lines and blocks is left of the file. -/
def atEnd : P Bool := do
  pure ((← get).toks.all fun t => t.tok == .newline || t.tok == .dedent)

/-- The compiler's error for a function's or a struct's body that holds
only its docstring (#939, #980). -/
def emptyBody : String :=
  "body must not be empty; use 'pass' or check that the lines below are indented"

/-- Reads the docstring that starts a function's or a struct's body, and
the end of its line, when it is the whole body, and says whether it was:
on the line of the `:` (`line`) unless the next line is deeper, and on lines of their own when the block ends after it. Such a
body is "body must not be empty", at the docstring's last line, unless
the file ends after it (#939, #980). An error at file scope is reported
before it (`fileScopeError`). -/
def docstringOnly (line : Bool) : P Bool := do
  unless ← atDocstring do return false
  let whole := match ← peek3 with
    | some (.indent _) => false
    | some .dedent => true
    | _ => line
  unless whole do return false
  let _ ← next
  unless ← atEnd do fail emptyBody
  let _ ← next
  pure true

/-- Reads the end of a simple statement: the end of its line, or a `;`
and then the end of the line or, as it says, another simple statement on
the same line, which must not be a compound one. -/
def lineEnd : P Bool := do
  if ← acceptSym ";" then
    if (← peek) == some .newline then
      let _ ← next
      pure false
    else
      ownLine
      pure true
  else
    expectNewline
    pure false

/-- Reads the expressions after the first one of a tuple written without
parentheses, `e₁, …, eₙ`, where a comma may follow the last. -/
def exprsRest : Nat → P (List Expr)
  | 0 => fail "a tuple too long"
  | n + 1 => do
    unless ← acceptSym "," do return []
    if (← peek).all (· matches .newline | .sym ";" | .sym "=" | .sym ":") then return []
    let e ← expr n
    pure (e :: (← exprsRest n))

/-- Reads the value of a declaration, an assignment or a `return`: an
expression, or a tuple written without parentheses (#1332). -/
def exprs (fuel : Nat) : P Expr := do
  let e ← expr fuel
  if ← atSym "," then return .call tupleCall (e :: (← exprsRest fuel))
  return e

/-- Reads what a statement binds, as `namePattern` does, where a part may be a
place that exists already, which `placed` reads as such: one after `var` or
`ref`, or in a `for`, if `loop` says so. -/
def targetPattern (stop : Tok → Bool) (n : Nat) (loop : Bool := false)
    (placed : Expr → P Expr := fun e => .place <$> targetPlace (!loop) e) : P Expr :=
  let part : P Expr := do placed (← expr n)
  -- The `in` of a `for` is no operator of its target.
  namePattern (do placed (← chain n).toExpr) (if loop then do placed (← arith n binaryLevels) else part) part stop n

/-- Whether a list pattern in the targets of an assignment, the tokens before
its `=`, has a part `*p`. The token before is `last`, and `opens` says of each
open bracket, the innermost first, whether it opens a list pattern. -/
def starsPart (last : Tok) (opens : List Bool) : List Token → Bool
  | [] => false
  | t :: ts =>
    let first := last matches .newline | .sym "(" | .sym "[" | .sym ","
    match t.tok with
    | .newline | .sym ";" => false
    | .sym "=" => !opens.isEmpty && starsPart t.tok opens ts
    | .sym "[" => starsPart t.tok (first :: opens) ts
    | .sym "(" | .sym "{" => starsPart t.tok (false :: opens) ts
    | .sym ")" | .sym "]" | .sym "}" => starsPart t.tok (opens.drop 1) ts
    | .sym "*" => (first && opens.head? == some true && assigns ts) || starsPart t.tok opens ts
    | tok => starsPart tok opens ts
where
  /-- Whether an `=` follows on the line. -/
  assigns (ts : List Token) : Bool :=
    (ts.takeWhile fun t => !(t.tok matches .newline | .sym ";")).any (·.tok == .sym "=")

/-- Whether the text that comes next is a pattern that assigns and that no
expression can be: one in brackets that an `=` or a comma follows, as in
`[a, *b] = e`, or one with a part `*p` in a list pattern. -/
def startsElements : P Bool := do
  let toks := (← get).toks
  if starsPart .newline [] toks then return true
  let some ⟨.sym "[", _⟩ := toks.head? | return false
  let some (_, rest) := closedBrackets 0 toks | return false
  return (rest.head?.any fun t => t.tok matches .sym "=" | .sym ",") && starsPart.assigns rest

/-- The parts `ps` of a pattern that assigns to places, each value among
them, such as a call, as the location that it returns (`callPlace`). -/
def namedParts : Nat → List Expr → P (List Expr)
  | 0, _ => fail "a pattern too deeply nested"
  | n + 1, ps => ps.mapM fun
    | .call "$tuple" qs => do pure (.call tupleCall (← namedParts n qs))
    | .call "$elements" qs | .list .unknown qs => do pure (.call elementsPart (← namedParts n qs))
    | .call "$star" [p] => do pure (.call starPart (← namedParts n [p]))
    | .call "$var" [p] => do pure (.call varPart (← namedParts n [p]))
    | .call "$ref" [p] => do pure (.call refPart (← namedParts n [p]))
    | .place p => pure (.place p)
    | e => do pure (.place (← callPlace (unnamedBraces e)))

/-- Records the lines of the statements `ss`, which one statement of the
text stands for: its first is recorded already. -/
def markParts (ss : List Stmt) : P (List Stmt) := do
  modify fun s => { s with lines := List.replicate (ss.length - 1) (s.lines.headD 0) ++ s.lines }
  pure ss

/-- The block `b` after `else:`, just read. An `if` alone gets a `pass` after
it, since it would be an `elif` otherwise, whose test is a block of its own
(`isElif`). -/
def elseBlock (b : List Stmt) : P (List Stmt) := do
  let apart := match b with
    | [.ifElse c _ _] => isTest c
    | _ => false
  if !apart then return b
  let _ ← markParts [.pass, .pass]
  pure (b ++ [.pass])

end MojoGrimoire.Parse
