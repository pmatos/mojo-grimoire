import MojoGrimoire.Parse.BuiltinNames
import MojoGrimoire.Parse.Expr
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
  ["if", "for", "while", "try", "with", "match", "async", "def", "fn", "struct", "trait",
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

/-- Whether the place `p` has an element in it, whose index a program
computes. -/
def hasElement : Place → Bool
  | .var _ => false
  | .field p _ | .transferred p => hasElement p
  | .index .. => true
  | .deref .. => true

/-- The place that the pattern `e` of a `for` or a `var` stores into, one
without elements: those of an element are read once more than the loop
runs, which the model does not follow (#1819). -/
def targetPlace (e : Expr) : P Place := do
  match e with
  | .place p => if hasElement p then fail "outside the subset: a pattern with an element in it" else pure p
  | _ => fail "expected a name"

/-- Reads what `var`, `ref` or `for` binds, up to the symbol that `stop`
tells, before which a comma may stand: a name, or a pattern `a, (b, c), _` as the tuple literal of its
parts. The compiler has no pattern `*b`: its part is a name that no element
of a tuple is bound to. -/
def namePattern (stop : Tok → Bool) : Nat → P Expr
  | 0 => fail "a pattern too long"
  | n + 1 => do
    let first ← part n
    if ← atSym "," then return .call tupleCall (first :: (← rest n)) else return first
where
  /-- Reads one part of a pattern. -/
  part (n : Nat) : P Expr := do
    if ← acceptKw "var" then
      match ← bare n with
      | .call "$var" [p] => pure (.call varPart [p])
      | p => pure (.call varPart [p])
    else if ← acceptKw "ref" then pure (.call refPart [← bare n])
    else bare n
  /-- Reads one part after a `var` of its own. -/
  bare (n : Nat) : P Expr := do
    if ← acceptSym "(" then
      let p ← namePattern (· == .sym ")") n
      expectSym ")"
      pure p
    else if ← acceptSym "*" then pure (.place (.var ("*" ++ (← declName))))
    else if (← peek2) == some (.sym ".") || (← peek2) == some (.sym "[") then
      return .place (← targetPlace (← chain n).toExpr)
    else pure (.place (.var (← declName)))
  /-- Reads the parts after the first, where a comma may follow the last. -/
  rest : Nat → P (List Expr)
    | 0 => fail "a pattern too long"
    | n + 1 => do
      unless ← acceptSym "," do return []
      if (← peek).any stop then return []
      let p ← part n
      pure (p :: (← rest n))

/-- The parts `ps` of a pattern that assigns to places, each value among
them, such as a call, as the location that it returns (`callPlace`). -/
def namedParts : Nat → List Expr → P (List Expr)
  | 0, _ => fail "a pattern too deeply nested"
  | n + 1, ps => ps.mapM fun
    | .call "$tuple" qs => do pure (.call tupleCall (← namedParts n qs))
    | .call "$var" [p] => do pure (.call varPart (← namedParts n [p]))
    | .call "$ref" [p] => do pure (.call refPart (← namedParts n [p]))
    | .place p => pure (.place p)
    | e => do pure (.place (← callPlace e))

/-- Records the lines of the statements `ss`, which one statement of the
text stands for: its first is recorded already. -/
def markParts (ss : List Stmt) : P (List Stmt) := do
  modify fun s => { s with lines := List.replicate (ss.length - 1) (s.lines.headD 0) ++ s.lines }
  pure ss

/-- The names that the statements `ss` of a line bind, the last first. -/
def boundIn (ss : List Stmt) : List Name :=
  ss.reverse.filterMap fun
    | .decl x .. | .refDecl x _ => some x
    | _ => none

end MojoGrimoire.Parse
