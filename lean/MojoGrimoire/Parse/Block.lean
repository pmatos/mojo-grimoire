import MojoGrimoire.Parse.Constants
import MojoGrimoire.Parse.PatternSyntax
import MojoGrimoire.Parse.StoredTarget

/-!
The parsing of statements and blocks.

A block follows a `:`: either simple statements on the same line, or
statements on the lines after it, indented further. Simple statements
share a line when `;` separates them, and a `;` may end the line, as in
`x = 1; print(x);` (#780). A `;` where a statement starts, `;;` and
`return;` are syntax errors, as the compiler fails to parse them, and so
is a compound statement after a `;` or on the line of a block's `:`, with
the compiler's first error. A `;` may also start the next line, even after
a `return` (`MojoGrimoire.Parse.layout`, #906). `elif` is an `if` in
the `else` block. `print(…)` is a statement of its own, and `x += e`,
`x -= e` and `x *= e` are calls of the callees `+=`, `-=` and `*=` with
`x` and `e`, which inference replaces: by `x.__iadd__(e)` when `x` is a
struct, and otherwise by `x = x + e`, `x = x - e` or `x = x * e` (#191).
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
statement. Any other is an expression statement whose value is discarded. A
`match` and the other statements that take a pattern are read as
`MojoGrimoire.Core.Pattern` describes (#1810). The line where each
statement starts is recorded with its function, for the check of the
constructs outside the subset (`MojoGrimoire.Parse.Subset`).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

mutual
/-- Reads a simple statement, one that holds no block. A call written to,
`f(x) = e` or `f(x) += e`, names the location that it returns (#1010). One
that takes a tuple apart stands for several (`unpackStmts`, #1332). -/
def simpleStmt (fuel : Nat) : P (List Stmt) :=
  match fuel with
  | 0 => fail "a statement too deeply nested"
  | n + 1 => do
    if ← acceptKw "pass" then pure [.pass]
    else if ← acceptSym "..." then
      modify fun s => { s with ellipsis := s.ellipsis.map fun _ => true }
      pure [.pass]
    else if ← acceptKw "assert" then
      let c ← expr n
      pure [.expr (.call assertCall (c :: (← if ← acceptSym "," then do pure [← expr n] else pure [])))]
    else if let some k ← loopExits.findM? acceptKw then
      pure [.loopExit (if k == "break" then .breakLoop else .continueLoop)]
    else if ← acceptKw "raise" then
      let bare := (← peek) == some .newline || (← peek) == some (.sym ";")
      let args ← if bare then pure [] else do pure [← expr n]
      pure [.expr (.call "$raise" args)]
    else if ← acceptKw "return" then
      let bare := (← peek) == some .newline || (← atSym ";") && (← get).last < (← curLine)
      if bare then pure [.ret none] else pure [.ret (some (← exprs n))]
    else if ← acceptKw "var" then
      let line := (← get).last
      let bound ← namePattern (fun t => t == .sym "=" || t == .sym ":") n
      if ← atSym "(" then throw ⟨line, "'var' patterns are only valid on the left side of an assignment"⟩
      let t ← if ← acceptSym ":" then pure (some (← annotation n)) else pure none
      let init ← if ← acceptSym "=" then pure (some (← exprs n)) else pure none
      match bound, t, init with
      | .place (.var "_"), none, some e => pure [.discard e]
      | .place (.var x), t, init => pure [.decl x (t.getD .unknown) init]
      | .call _ ps, t, some e => pure (unpackStmts .var ps (t.getD .unknown) e)
      | _, _, _ => fail "expected `=` after a pattern"
    else if ← acceptKw "ref" then
      let bound ← namePattern (fun t => t == .sym "=" || t == .sym ":") n
      let t ← if (bound matches .place (.var _)) && (← acceptSym ":") then pure (some (← annotation n)) else pure none
      expectSym "="
      match bound with
      | .call _ ps => pure (unpackStmts .ref ps .unknown (← exprs n))
      | .place (.var "_") => pure [.discard (← expr n)]
      | .place (.var x) =>
        let e ← expr n
        pure [.refDecl x (t.elim e fun t => .call typedRefCall [.list t [], e])]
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
    let e ← compareRest n e
    assignRest n (← condRest n (← orRest n (← andRest n e)))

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
    if ← acceptKw "if" then ifRest none n
    else if ← acceptKw "match" then matchRest "$match" n
    else if ← acceptKw "guard" then guardRest n
    else if ← acceptKw "comptime" then ctStmt n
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
    else if ← acceptKw "def" then
      let h ← nestedHead expr annotation (fun k => markInferred <$> ctParams k .either) n
      let body ← withLocals (h.params.map (·.name)) (block true n)
      modify fun st => { st with locals := h.name :: st.locals }
      pure [nestedStmt h body]
    else if ← acceptKw "while" then
      let start := (← get).lines
      let (c, names) ← condition n
      let _ ← markParts (.pass :: names)
      loopElse start (.whileLoop c (names ++ (← withLocals (boundIn names) (block false n)))) n
    else if ← acceptKw "with" then withRest n
    else if ← acceptKw "for" then
      let start := (← get).lines
      markStmt
      let binding ← loopKeyword
      let stored := binding == .plain && [some (.sym "."), some (.sym "[")].contains (← peek2)
      let bound ← if stored then pure (.place (.var targetName)) else namePattern (fun _ => false) n
      let target ← if stored then storedTarget (chain n) else pure []
      expectKw "in"
      let source ← expr n
      let (x, parts) := loopTarget binding bound
      let parts := target ++ parts
      let _ ← markParts (.pass :: parts)
      let body ← withLocals (x :: boundIn parts) (block false n)
      loopElse start (.whileLoop (.call binding.header [source]) (.decl x .unknown none :: parts ++ body)) n
    else simpleStmts n

/-- Reads the `else` block of the loop `loop`, just read, if it has one: an
`if` under the head `$else`, whose first block is the loop
(`MojoGrimoire.Parse.joinElse`, #1819). Both are recorded at the line of the
loop, where `start` ends. -/
def loopElse (start : List Nat) (loop : Stmt) (fuel : Nat) : P (List Stmt) :=
  match fuel with
  | 0 => fail "a statement too deeply nested"
  | n + 1 => do
    unless ← acceptKw "else" do return [loop]
    modify fun st =>
      { st with lines := st.lines.take (st.lines.length - start.length) ++ start.take 1 ++ start }
    pure [.ifElse (.call "$else" []) [loop] (← block false n)]

/-- Reads the rest of a `with` after its keyword, or after the comma that ends
a manager and its target: `with A, B: body` is `with A:` around `with B: body`
(`withForm`, #1821). -/
def withRest (fuel : Nat) : P (List Stmt) :=
  match fuel with
  | 0 => fail "a statement too deeply nested"
  | n + 1 => do
    let held := heldManager (← expr n)
    let target ← if ← acceptKw "as" then some <$> withTarget n else pure none
    let taken := bindEntered target (enterCall held.2)
    let _ ← markParts (.pass :: .pass :: .pass :: held.1 ++ taken.1)
    let body ← withLocals (boundIn taken.1) (do
      if ← acceptSym "," then
        markStmt
        withRest n
      else block false n)
    pure [withForm held taken body]

/-- Reads what follows the `as` of a `with`: a name after an optional `var` or
`ref`, a pattern in parentheses, or a place that exists. -/
def withTarget (fuel : Nat) : P WithTarget :=
  match fuel with
  | 0 => fail "an expression too long"
  | n + 1 => do
    let written ← if ← acceptKw "var" then pure (some PatternKind.var)
      else if ← acceptKw "ref" then pure (some .ref) else pure none
    match written with
    | some k => if ← atSym "(" then pure (k, ← namePattern (· == .sym ":") n) else pure (k, .place (.var (← declName)))
    | none => pure (.var, ← expr n)

/-- Reads a statement after its `comptime`: an `if` or a `for` whose
condition or values are known before the program runs, a claim, or a
constant (#1814). -/
def ctStmt (fuel : Nat) : P (List Stmt) :=
  match fuel with
  | 0 => fail "a statement too deeply nested"
  | n + 1 => do
    if ← acceptKw "if" then ifRest (some ctIfCall) n
    else if ← acceptKw "match" then matchRest "$ctmatch" n
    else if ← acceptKw "for" then
      markStmt
      let x ← declName
      expectKw "in"
      let source ← expr n
      let body ← withLocals [x] (block false n)
      pure [.whileLoop (.call ctForCall [source]) (.decl x .unknown none :: body)]
    else
      let s ← if ← acceptKw "assert" then ctAssert n else ctConstant n
      if ← lineEnd then
        markStmt
        pure (s :: (← simpleStmts n))
      else pure [s]

/-- Reads the rest of an `if` or `elif`, after its keyword, and gives the
`if` with its condition, under the callee `mark` for a `comptime if`. An
`elif` is a statement of its own, in the `else` block, and is recorded so. -/
def ifRest (mark : Option Name) (fuel : Nat) : P (List Stmt) :=
  match fuel with
  | 0 => fail "a statement too deeply nested"
  | n + 1 => do
    let (c, names) ← condition n
    let c := mark.elim c (.call · [c])
    let _ ← markParts (.pass :: names)
    let a ← withLocals (boundIn names) (block false n)
    let a := names ++ a
    if ← acceptKw "elif" then
      markStmt
      pure [.ifElse c a (← ifRest mark n)]
    else if ← acceptKw "else" then pure [.ifElse c a (← block false n)]
    else pure [.ifElse c a []]

/-- Reads the condition of an `if` or a `while`: an expression, or
`case p = e`, with the statements that declare the names of `p`. -/
def condition (fuel : Nat) : P (Expr × List Stmt) :=
  match fuel with
  | 0 => fail "an expression too deeply nested"
  | n + 1 => do
    unless ← acceptKw "case" do return (← expr n, [])
    let (p, names) ← pattern false n
    expectSym "="
    pure (.call "$ifcase" [p, ← expr n], names)

/-- Reads the rest of a `match`, or of a `comptime match`, whose head is
`f`: its subject, and its cases, which are indented or stand at the column
of the `match`. -/
def matchRest (f : Name) (fuel : Nat) : P (List Stmt) :=
  match fuel with
  | 0 => fail "a statement too deeply nested"
  | n + 1 => do
    let line := (← get).last
    let e ← exprs n
    expectSym ":"
    unless ← atKw "case" do expectNewline
    let cs ← match ← peek with
      | some (.indent _) => do
        let _ ← next
        let cs ← matchCases n
        unless cs.isEmpty || (← next) == .dedent do fail "expected a `case`"
        pure cs
      | _ => matchCases n
    if cs.isEmpty then throw ⟨line, "'match' statement must have at least one 'case' block"⟩
    pure [.ifElse (.call f [e]) cs []]

/-- Reads the cases of a `match`. -/
def matchCases (fuel : Nat) : P (List Stmt) :=
  match fuel with
  | 0 => fail "a `match` too long"
  | n + 1 => do
    unless ← atKw "case" do return []
    markStmt
    let _ ← next
    let (p, names) ← pattern true n
    let locals := boundIn names
    let c ← if ← acceptKw "if" then do pure [Stmt.expr (.call "$when" [← withLocals locals (expr n)])] else pure []
    let _ ← markParts (.pass :: names ++ c)
    let body ← withLocals locals (block false n)
    pure (.ifElse (.call "$of" [p]) (names ++ c ++ body) [] :: (← matchCases n))

/-- Reads the rest of a `guard`: the statements that declare the names of
its pattern, if it has one, come after it. -/
def guardRest (fuel : Nat) : P (List Stmt) :=
  match fuel with
  | 0 => fail "a statement too deeply nested"
  | n + 1 => do
    let (c, names) ← condition n
    let c : Expr := match c with
      | .call "$ifcase" es => .call "$guardcase" es
      | c => .call "$guard" [c]
    unless ← acceptKw "else" do fail "expected 'else' after guard condition"
    let b ← block false n
    let ss ← markParts (.ifElse c [] b :: names)
    modify fun st => { st with locals := boundIn names ++ st.locals }
    pure ss

/-- Reads a block, from its `:`, with whether it is a function's body. The
simple statements on the same line are recorded where they start. A
function's docstring, a string literal alone at the start of its body, is
skipped on lines of its own, and on the line of the `:` it is a statement
of its own. A body that holds only the docstring, where it is no syntax
error, is read as `pass`, recorded at the docstring's line
(`docstringOnly`, #980). A block may be empty only where the file ends. -/
def block (doc : Bool) (fuel : Nat) : P (List Stmt) :=
  match fuel with
  | 0 => fail "a block too deeply nested"
  | n + 1 => withLocals [] do
    expectSym ":"
    if (← peek) == some .newline then
      expectNewline
      if ← atEnd then
        markStmt
        return [.pass]
      if !doc && (← peek2) matches some (.indent _) then failBefore emptyBody
      let some (.indent _) ← peek | failBefore emptyBody
      let _ ← next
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
