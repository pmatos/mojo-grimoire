import MojoGrimoire.Parse.BuiltinNames
import MojoGrimoire.Parse.Expr

/-!
The parsing of statements and blocks.

A block follows a `:`: either simple statements on the same line, or
statements on the lines after it, indented further. Simple statements
share a line when `;` separates them, and a `;` may end the line, as in
`x = 1; print(x);` (#780). A `;` where a statement starts, `;;` and
`return;` are syntax errors, as the compiler fails to parse them, and so
is a compound statement after a `;` or on the line of a block's `:`, with
the compiler's first error. A `;` that starts a line, the lexer's
`lineSemi`, ends the simple statement on the line before, as a `;` on its
line would, when it stands further right than the innermost `if`, `def`
or `struct` around that statement: a `while` does not count. Elsewhere it
is a `;` where a statement starts, a syntax error, as in the compiler
(#906). `elif` is an `if` in
the `else` block. `print(…)` is a statement of its own, and `x += e`,
`x -= e` and `x *= e` are calls of the callees `+=`, `-=` and `*=` with
`x` and `e`, which inference replaces: by `x.__iadd__(e)` when `x` is a
struct, and otherwise by `x = x + e`, `x = x - e` or `x = x * e` (#191).
A slice assigned or augmented is an expression statement of its own
(`sliceStore`).
No name of a program is such a callee. `_ = e` is the statement
`discard e` (#250), and so are `var _ = e` and `ref _ = e`, which declare
nothing, so that a read of `_` after either is `unknownVariable` (#399,
#756). The typed discard `_: T = e`, also written `var _: T = e`, and
`_: T` or `var _: T` with no value, are the declaration of `_`, which binds
nothing either: the checker checks `e` against `T` by reference and the
value is discarded as `_ = e`'s (#401, #756). A bare `var _` is a
declaration of `_` with no type, which reads the discard pattern. A free
function, a struct or a field cannot be named `_` (#770). `break` and
`continue` are the statement `loopExit` (#276). A string
literal on a line of its own is skipped. The first statement of a
function's body, when it is one, is the function's docstring, which is no
statement: a `;` that starts the next line is a syntax error. Any other is
an expression statement whose value is discarded, and a `;` that starts
the next line continues it, as in the compiler (#906). The line where each
statement starts is recorded with its function, for the check of the
constructs outside the subset (`MojoGrimoire.Parse.Subset`).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- The augmented assignment operators. -/
def augOps : List (String × BinOp) := [("+=", .add), ("-=", .sub), ("*=", .mul)]

/-- The callee of the augmented assignment of the operator `op`, as the
parser reads it, for inference to replace. -/
def augCallee (op : BinOp) : Name :=
  ((augOps.find? (·.2 == op)).map (·.1)).getD "+="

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

/-- The compiler's error for a function's or a struct's body that holds
only its docstring (#939, #980). -/
def emptyBody : String :=
  "body must not be empty; use 'pass' or check that the lines below are indented"

/-- The line of a file-scope error that precedes an empty-body error:
most statements, a declaration with no bindable name, or a semicolon
at column zero. A named declaration and bare `pass`, `break`, `continue`
or `...` leave the empty-body error first (#980). The blocks open before
`ts` are those that its dedents close beyond its indents, since the file
closes them all. -/
def laterTopLevel (ts : List Token) : Option Nat :=
  let top := ts.foldl (init := (0 : Int)) fun d t => match t.tok with
    | .indent _ => d + 1
    | .dedent => d - 1
    | _ => d
  go top 0 true ts
where
  go (top depth : Int) (start : Bool) : List Token → Option Nat
    | [] => none
    | t :: ts => match t.tok with
      | .indent _ => go top (depth + 1) start ts
      | .dedent => go top (depth - 1) start ts
      | .newline => go top depth true ts
      | .lineSemi 0 => some t.line
      | .lineSemi _ => go top depth false ts
      | _ =>
        if start && depth == top then
          match t.tok with
          | .ident "pass" | .ident "break" | .ident "continue" | .sym "." =>
            let line := ((t :: ts).takeWhile (·.tok != .newline)).map (·.tok)
            let parts := line.splitOn (.sym ";")
            let parts := if parts.getLast? == some [] then parts.dropLast else parts
            let bare := parts.all fun (part : List Tok) => match part with
              | [.ident "pass"] | [.ident "break"] | [.ident "continue"] => true
              | [.sym ".", .sym ".", .sym "."] => true
              | _ => false
            if bare then go top depth false ts else some t.line
          | .ident "def" | .ident "struct" | .ident "fn" | .ident "trait" =>
            if (bindingName.run { toks := ts, lines := [], bodies := [] }).isOk then
              go top depth false ts
            else some t.line
          | .ident "comptime" | .ident "from" | .ident "import" | .sym "@" =>
            go top depth false ts
          | _ => some t.line
        else go top depth false ts

/-- Reads the docstring that starts a function's or a struct's body, and
the end of its line, when it is the whole body, and says whether it was:
on the line of the `:` (`line`) unless the next line is deeper or starts
with `;`, and on lines of their own when the block ends after it. Such a
body is "body must not be empty", at the docstring's last line, unless
the file ends after it, or a later file-scope error comes first
(`laterTopLevel`, #939, #980). Keep that error's line to avoid rescanning
for each earlier docstring-only body. -/
def docstringOnly (line : Bool) : P Bool := do
  unless ← atDocstring do return false
  let whole := match ← peek3 with
    | some (.lineSemi _) | some (.indent _) => false
    | some .dedent => true
    | _ => line
  unless whole do return false
  let _ ← next
  let line ← curLine
  let rest := (← get).toks.drop 1
  if (← get).earlyFileError ≤ line && !rest.all (fun t => t.tok == .newline || t.tok == .dedent) then
    let some errorLine := laterTopLevel rest | fail emptyBody
    modify fun s => { s with earlyFileError := errorLine }
  let _ ← next
  pure true

/-- Reads the end of a simple statement: the end of its line, or a `;`
and then the end of the line or, as it says, another simple statement on
the same line, which must not be a compound one. A `;` that starts the
next line, past the context, is such a `;` (`acceptLineSemi`, #906). -/
def lineEnd : P Bool := do
  let semi ← if ← acceptSym ";" then pure true else acceptLineSemi
  if semi then
    if (← peek) == some .newline then
      let _ ← next
      pure false
    else
      ownLine
      pure true
  else
    expectNewline
    pure false

mutual
/-- Reads a simple statement, one that holds no block. -/
def simpleStmt (fuel : Nat) : P Stmt :=
  match fuel with
  | 0 => fail "a statement too deeply nested"
  | n + 1 => do
    if ← acceptKw "pass" then pure .pass
    else if let some k ← loopExits.findM? acceptKw then
      pure (.loopExit (if k == "break" then .breakLoop else .continueLoop))
    else if ← acceptKw "return" then
      if (← peek) == some .newline then pure (.ret none) else pure (.ret (some (← expr n)))
    else if ← acceptKw "var" then
      let x ← declName
      let t ← if ← acceptSym ":" then pure (some (← ty n)) else pure none
      let init ← if ← acceptSym "=" then pure (some (← expr n)) else pure none
      match x, t, init with
      | "_", none, some e => pure (.discard e)
      | _, t, init => pure (.decl x (t.getD .unknown) init)
    else if ← acceptKw "ref" then
      let x ← declName
      expectSym "="
      let e ← expr n
      pure (if x == "_" then .discard e else .refDecl x e)
    else
      match (← peek), (← peek2) with
      | some (.sym "-"), _ | some (.ident "not"), _ =>
        pure (exprStmt (← expr n))
      | _, _ =>
        match ← chain n with
        | .expr e => do
          if let some store := sliceStore e then
            if (← acceptSym "=") || (← acceptOp augOps).isSome then
              let _ ← expr n
              return .expr store
          pure (exprStmt (← exprTail n e))
        | .place lhs => do
          if lhs == .var "_" && (← atSym ":") then
            expectSym ":"
            let t ← ty n
            let init ← if ← acceptSym "=" then pure (some (← expr n)) else pure none
            pure (.decl "_" t init)
          else if ← acceptSym "=" then
            let e ← expr n
            pure (if lhs == .var "_" then .discard e else .assign lhs e)
          else match ← acceptOp augOps with
            | some op => pure (.expr (.call (augCallee op) [.place lhs, ← expr n]))
            | none => pure (exprStmt (← exprTail n (.place lhs)))
/-- Reads the rest of an expression whose first postfix chain is `e`. -/
def exprTail (fuel : Nat) (e : Expr) : P Expr :=
  match fuel with
  | 0 => fail "an expression too long"
  | n + 1 => do
    let e ← sumRest n (← productRest n e)
    let e ← match ← acceptOp compOps with
      | some op => pure (.binary op e (← sum n))
      | none => pure e
    orRest n (← andRest n e)

/-- Reads simple statements that `;` separates, an optional `;` after
them and the end of their line, and records where each after the first
starts. -/
def simpleStmts (fuel : Nat) : P (List Stmt) :=
  match fuel with
  | 0 => fail "a line too long"
  | n + 1 => do
    let s ← simpleStmt n
    match s with
    | .decl x .. | .refDecl x _ => modify fun st => { st with locals := x :: st.locals }
    | _ => pure ()
    if ← lineEnd then
      markStmt
      pure (s :: (← simpleStmts n))
    else pure [s]

/-- Reads a compound statement, or the simple statements of a line, and
records where each starts. -/
def stmt (fuel : Nat) : P (List Stmt) :=
  match fuel with
  | 0 => fail "a statement too deeply nested"
  | n + 1 => do
    markStmt
    if ← acceptKw "if" then pure [← withCtx (ifRest n)]
    else if ← acceptKw "while" then
      let c ← expr n
      pure [.whileLoop c (← block false n)]
    else simpleStmts n

/-- Reads the rest of an `if` or `elif`, after its keyword. An `elif` is a
statement of its own, in the `else` block, and is recorded so. -/
def ifRest (fuel : Nat) : P Stmt :=
  match fuel with
  | 0 => fail "a statement too deeply nested"
  | n + 1 => do
    let c ← expr n
    let a ← block false n
    if ← acceptKw "elif" then
      markStmt
      pure (.ifElse c a [← ifRest n])
    else if ← acceptKw "else" then pure (.ifElse c a (← block false n))
    else pure (.ifElse c a [])

/-- Reads a block, from its `:`, with whether it is a function's body. The
simple statements on the same line are recorded where they start. A
function's docstring, a string literal alone at the start of its body, is
skipped on lines of its own, and on the line of the `:` it is a statement
of its own, which a `;` that starts the next line does not continue
(#906). A body that holds only the docstring, where it is no syntax
error, is read as `pass`, recorded at the docstring's line
(`docstringOnly`, #980). -/
def block (doc : Bool) (fuel : Nat) : P (List Stmt) :=
  match fuel with
  | 0 => fail "a block too deeply nested"
  | n + 1 => withLocals [] do
    expectSym ":"
    if (← peek) == some .newline then
      expectNewline
      let some (.indent col) ← peek | fail "expected an indented block"
      let _ ← next
      withBlock col do
        if doc && (← atDocstring) then
          let l ← curLine
          if ← docstringOnly false then
            modify fun s => { s with lines := l :: s.lines }
            let _ ← stmts n
            return [.pass]
          let _ ← next
          let _ ← next
        stmts n
    else
      ownLine
      markStmt
      if doc then
        if ← docstringOnly true then return [.pass]
      if doc && (← atDocstring) then
        let s ← simpleStmt n
        expectNewline
        pure [s]
      else simpleStmts n

/-- Reads statements up to the end of their block, and the dedent that ends
it. A string literal alone on its line is skipped, but a `;` that starts
the next line continues it, with the statements after the `;` (#906). -/
def stmts (fuel : Nat) : P (List Stmt) :=
  match fuel with
  | 0 => fail "a block too long"
  | n + 1 => do
    match ← peek with
    | some .dedent => let _ ← next; pure []
    | some .newline => let _ ← next; stmts n
    | _ =>
      if ← atDocstring then
        let _ ← next
        if ← lineEnd then
          markStmt
          pure ((← simpleStmts n) ++ (← stmts n))
        else stmts n
      else pure ((← stmt n) ++ (← stmts n))
end

end MojoGrimoire.Parse
