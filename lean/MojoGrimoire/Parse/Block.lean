import MojoGrimoire.Parse.BuiltinNames
import MojoGrimoire.Parse.Expr
import MojoGrimoire.Parse.Unpacking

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
or `struct` around that statement. Neither `while` nor `for` counts. Elsewhere it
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
`continue` are the statement `loopExit` (#276). A `for` is read as a
loop whose `$for` head holds the iterable and whose first declaration
binds the counter. This puts the iterable in the enclosing scope and the
counter in the body before inference introduces a cursor (#1029). A string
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

/-- Reads the docstring that starts a function's or a struct's body, and
the end of its line, when it is the whole body, and says whether it was:
on the line of the `:` (`line`) unless the next line is deeper or starts
with `;`, and on lines of their own when the block ends after it. Such a
body is "body must not be empty", at the docstring's last line, unless
the file ends after it (#939, #980). An error at file scope is reported
before it (`fileScopeError`). -/
def docstringOnly (line : Bool) : P Bool := do
  unless ← atDocstring do return false
  let whole := match ← peek3 with
    | some (.lineSemi _) | some (.indent _) => false
    | some .dedent => true
    | _ => line
  unless whole do return false
  let _ ← next
  unless ((← get).toks.drop 1).all (fun t => t.tok == .newline || t.tok == .dedent) do
    fail emptyBody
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

/-- Reads the expressions after the first one of a tuple written without
parentheses, `e₁, …, eₙ`, where a comma may follow the last. -/
def exprsRest : Nat → P (List Expr)
  | 0 => fail "a tuple too long"
  | n + 1 => do
    unless ← acceptSym "," do return []
    if (← peek).all (· matches .newline | .sym ";" | .sym "=") then return []
    let e ← expr n
    pure (e :: (← exprsRest n))

/-- Reads the value of a declaration, an assignment or a `return`: an
expression, or a tuple written without parentheses (#1332). -/
def exprs (fuel : Nat) : P Expr := do
  let e ← expr fuel
  if ← atSym "," then return .call tupleCall (e :: (← exprsRest fuel))
  return e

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
    if ← acceptSym "(" then
      let p ← namePattern (· == .sym ")") n
      expectSym ")"
      pure p
    else if ← acceptSym "*" then pure (.place (.var ("*" ++ (← declName))))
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

mutual
/-- Reads a simple statement, one that holds no block. A call written to,
`f(x) = e` or `f(x) += e`, names the location that it returns (#1010). One
that takes a tuple apart stands for several (`unpackStmts`, #1332). -/
def simpleStmt (fuel : Nat) : P (List Stmt) :=
  match fuel with
  | 0 => fail "a statement too deeply nested"
  | n + 1 => do
    if ← acceptKw "pass" then pure [.pass]
    else if (← get).ellipsis.isSome && (← peek) == some (.sym ".") &&
        (← peek2) == some (.sym ".") && (← peek3) == some (.sym ".") then
      let _ ← next
      let _ ← next
      let _ ← next
      modify fun s => { s with ellipsis := some true }
      pure [.pass]
    else if let some k ← loopExits.findM? acceptKw then
      pure [.loopExit (if k == "break" then .breakLoop else .continueLoop)]
    else if ← acceptKw "raise" then
      let bare := (← peek) == some .newline || (← peek) == some (.sym ";")
      let args ← if bare then pure [] else do pure [← expr n]
      pure [.expr (.call "$raise" args)]
    else if ← acceptKw "return" then
      if (← peek) == some .newline then pure [.ret none] else pure [.ret (some (← exprs n))]
    else if ← acceptKw "var" then
      let bound ← namePattern (fun t => t == .sym "=" || t == .sym ":") n
      let t ← if ← acceptSym ":" then pure (some (← annotation n)) else pure none
      let init ← if ← acceptSym "=" then pure (some (← exprs n)) else pure none
      match bound, t, init with
      | .place (.var "_"), none, some e => pure [.discard e]
      | .place (.var x), t, init => pure [.decl x (t.getD .unknown) init]
      | .call _ ps, t, some e => pure (unpackStmts .var ps (t.getD .unknown) e)
      | _, _, _ => fail "expected `=` after a pattern"
    else if ← acceptKw "ref" then
      let bound ← namePattern (· == .sym "=") n
      expectSym "="
      match bound with
      | .call _ ps => pure (unpackStmts .ref ps .unknown (← exprs n))
      | .place (.var "_") => pure [.discard (← expr n)]
      | .place (.var x) => pure [.refDecl x (← expr n)]
      | _ => fail "expected a name"
    else
      match (← peek), (← peek2) with
      | some (.sym "-"), _ | some (.sym "+"), _ | some (.sym "~"), _ | some (.ident "not"), _ =>
        pure [exprStmt (← expr n)]
      | _, _ =>
        let first ← chain n
        if ← atSym "," then
          return ← patternRest n (first.toExpr :: (← exprsRest n))
        match first with
        | .expr (.call "$tuple" es) => patternRest n es
        | .expr e => do
          if let some store := sliceStore e then
            if (← acceptSym "=") || (← acceptOp augOps).isSome then
              let _ ← expr n
              return [.expr store]
          -- A call that returns a reference is a place to write (#1010).
          if (e matches .call .. | .method ..) && (← atSym "=") then
            expectSym "="
            return [.assign (← callPlace e) (← exprs n)]
          if e matches .call .. | .method .. then
            if let some op ← acceptOp augOps then
              return [.expr (.call (augCallee op) [.place (← callPlace e), ← expr n])]
          pure [exprStmt (← exprTail n e)]
        | .place lhs => do
          if lhs == .var "_" && (← atSym ":") then
            expectSym ":"
            let t ← annotation n
            let init ← if ← acceptSym "=" then pure (some (← expr n)) else pure none
            pure [.decl "_" t init]
          else if ← acceptSym "=" then
            let e ← exprs n
            pure [if lhs == .var "_" then .discard e else .assign lhs e]
          else match ← acceptOp augOps with
            | some op => pure [.expr (.call (augCallee op) [.place lhs, ← expr n])]
            | none => pure [exprStmt (← exprTail n (.place lhs))]

/-- Reads the rest of a statement that starts with the tuple of the parts
`ps`: the value that `a, b = e` takes apart, or nothing more than an
expression. `a, b += e` is read as `(a, b) + e`: a tuple has neither
operator. -/
def patternRest (fuel : Nat) (ps : List Expr) : P (List Stmt) :=
  match fuel with
  | 0 => fail "a statement too deeply nested"
  | n + 1 => do
    if ← acceptSym "=" then
      let ps ← namedParts unpackDepth ps
      return unpackStmts .assign ps .unknown (← exprs n)
    if let some op ← acceptOp augOps then
      return [.expr (.binary op (.call tupleCall ps) (← expr n))]
    pure [exprStmt (← exprTail n (.call tupleCall ps))]

/-- Reads the rest of an expression whose first postfix chain is `e`. -/
def exprTail (fuel : Nat) (e : Expr) : P Expr :=
  match fuel with
  | 0 => fail "an expression too long"
  | n + 1 => do
    let e ← powRest n e
    -- From the tightest level out, each reads what follows `e` on it.
    let (e, _) ← binaryLevels.foldrM (init := (e, [])) fun ops (e, tighter) => do
      pure (← arithRest n ops tighter e, ops :: tighter)
    let e ← if let some f ← acceptIs then pure (.call f [e, ← arith n binaryLevels]) else match ← acceptOp compOps with
      | some op => pure (.binary op e (← arith n binaryLevels))
      | none => pure e
    condRest n (← orRest n (← andRest n e))

/-- Reads simple statements that `;` separates, an optional `;` after
them and the end of their line, and records where each after the first
starts. -/
def simpleStmts (fuel : Nat) : P (List Stmt) :=
  match fuel with
  | 0 => fail "a line too long"
  | n + 1 => do
    let ss ← markParts (← simpleStmt n)
    modify fun st => { st with locals := boundIn ss ++ st.locals }
    if ← lineEnd then
      markStmt
      pure (ss ++ (← simpleStmts n))
    else pure ss

/-- Reads a compound statement, or the simple statements of a line, and
records where each starts. A `for` records in its head how it binds each
element (`LoopBinding`): `for var` and `for ref` (#1594). -/
def stmt (fuel : Nat) : P (List Stmt) :=
  match fuel with
  | 0 => fail "a statement too deeply nested"
  | n + 1 => do
    markStmt
    if ← acceptKw "if" then withCtx (ifRest n)
    else if ← acceptKw "try" then
      let start := (← get).lines
      let body ← block false n
      let bodyLines := (← get).lines
      let caught ← acceptKw "except"
      let guarded ← if caught then do
        let handler ← if (← peek) == some (.sym ":") then block false n else do
          markStmt
          let x ← declName
          let rest ← withLocals [x] (block false n)
          pure (.decl x .unknown (some (.call "$caught" [])) :: rest)
        let success ← if ← acceptKw "else" then do
          -- The normal continuation nests with the protected body, before
          -- the handler in the tree. Keep line metadata in that same order.
          let handlerLines := (← get).lines.take ((← get).lines.length - bodyLines.length)
          modify fun st => { st with lines := bodyLines }
          let rest ← block false n
          modify fun st =>
            let lines := st.lines.take (st.lines.length - start.length) ++ start.take 1 ++ start
            { st with lines := handlerLines ++ lines }
          pure [.ifElse (.call "$success" []) body rest]
        else pure body
        pure [.ifElse (.call "$try" []) success handler]
      else pure body
      if ← acceptKw "finally" then
        if caught then
          modify fun st =>
            let lines := st.lines.take (st.lines.length - start.length) ++ start.take 1 ++ start
            { st with lines }
        pure [.ifElse (.call "$finally" []) guarded (← block false n)]
      else if caught then pure guarded
      else fail "expected 'except' or 'finally' block"
    else if ← acceptKw "while" then
      let c ← expr n
      pure [.whileLoop c (← block false n)]
    else if ← acceptKw "for" then
      markStmt
      let binding ← if ← acceptKw "var" then pure LoopBinding.var
        else if ← acceptKw "ref" then pure .ref else pure .plain
      let bound ← namePattern (fun _ => false) n
      expectKw "in"
      let source ← expr n
      let kind : PatternKind := if binding == .var then .var else .ref
      let (x, parts) : Name × List Stmt := match bound with
        | .place (.var x) => (x, [])
        | .call _ ps => (unpackName, unpackInto kind unpackDepth unpackName ps)
        | _ => ("_", [])
      let _ ← markParts (.pass :: parts)
      let body ← withLocals (x :: boundIn parts) (block false n)
      pure [.whileLoop (.call binding.header [source]) (.decl x .unknown none :: parts ++ body)]
    else simpleStmts n

/-- Reads the rest of an `if` or `elif`, after its keyword, and gives the
`if` with its condition. An
`elif` is a statement of its own, in the `else` block, and is recorded so. -/
def ifRest (fuel : Nat) : P (List Stmt) :=
  match fuel with
  | 0 => fail "a statement too deeply nested"
  | n + 1 => do
    let c ← expr n
    let a ← block false n
    if ← acceptKw "elif" then
      markStmt
      pure [.ifElse c a (← ifRest n)]
    else if ← acceptKw "else" then pure [.ifElse c a (← block false n)]
    else pure [.ifElse c a []]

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
        let ss ← simpleStmt n
        expectNewline
        pure ss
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
