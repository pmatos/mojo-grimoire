import MojoGrimoire.Parse.BuiltinNames
import MojoGrimoire.Parse.Expr

/-!
The parsing of statements, blocks, functions, structs and programs.

A block follows a `:`: either simple statements on the same line, or
statements on the lines after it, indented further. Simple statements
share a line when `;` separates them, and a `;` may end the line, as in
`x = 1; print(x);` (#780). A `;` where a statement starts, `;;` and
`return;` are syntax errors, as the compiler fails to parse them, and so
is a compound statement after a `;` or on the line of a block's `:`, with
the compiler's first error. `elif` is an `if` in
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
declaration of `_` with no type, which reads the discard pattern. A
function, a struct or a field may still be named `_` (#770). `break` and
`continue` are calls of callees of their names too (`loopExits`). A string
literal on a line of its own, a docstring, is skipped. The line where each statement
starts is recorded with its function, and each function with its struct
and the line of its `def`, for the check of the constructs outside the
subset (`MojoGrimoire.Parse.Subset`). A function or a method declared
with `fn`, which the compiler removed, is a syntax error, as the compiler
fails to parse it (#434).

A struct's `self` parameters may be written without a type: the struct is
their type. A struct's conformances are recorded in the order written,
for the check of their names (#435), and say how it is copied:
`ImplicitlyCopyable` implicitly, as `TrivialRegisterPassable`, which
implies it (#164); `Copyable` explicitly; and otherwise not at all.
`TrivialRegisterPassable` also makes it used by value (#217).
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

mutual
/-- Reads a simple statement, one that holds no block. -/
def simpleStmt (fuel : Nat) : P Stmt :=
  match fuel with
  | 0 => fail "a statement too deeply nested"
  | n + 1 => do
    if ← acceptKw "pass" then pure .pass
    else if let some k ← loopExits.findM? acceptKw then pure (.expr (.call k []))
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
        | .expr e => do pure (exprStmt (← exprTail n e))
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
    if ← acceptKw "if" then pure [← ifRest n]
    else if ← acceptKw "while" then
      let c ← expr n
      pure [.whileLoop c (← block n)]
    else simpleStmts n

/-- Reads the rest of an `if` or `elif`, after its keyword. An `elif` is a
statement of its own, in the `else` block, and is recorded so. -/
def ifRest (fuel : Nat) : P Stmt :=
  match fuel with
  | 0 => fail "a statement too deeply nested"
  | n + 1 => do
    let c ← expr n
    let a ← block n
    if ← acceptKw "elif" then
      markStmt
      pure (.ifElse c a [← ifRest n])
    else if ← acceptKw "else" then pure (.ifElse c a (← block n))
    else pure (.ifElse c a [])

/-- Reads a block, from its `:`. The simple statements on the same line
are recorded where they start. -/
def block (fuel : Nat) : P (List Stmt) :=
  match fuel with
  | 0 => fail "a block too deeply nested"
  | n + 1 => do
    expectSym ":"
    if (← peek) == some .newline then
      expectNewline
      unless (← peek) == some .indent do fail "expected an indented block"
      let _ ← next
      stmts n
    else
      ownLine
      markStmt
      simpleStmts n

/-- Reads statements up to the end of their block, and the dedent that ends
it. A docstring is skipped. -/
def stmts (fuel : Nat) : P (List Stmt) :=
  match fuel with
  | 0 => fail "a block too long"
  | n + 1 => do
    match ← peek with
    | some .dedent => let _ ← next; pure []
    | some .newline => let _ ← next; stmts n
    | some (.str _) =>
      if (← peek2) == some .newline then
        let _ ← next
        let _ ← next
        stmts n
      else pure ((← stmt n) ++ (← stmts n))
    | _ => pure ((← stmt n) ++ (← stmts n))
end

/-- Reads an argument convention, if one is next. `imm` is the immutable
convention, which the checker calls `read`. As in the compiler, `read` where
a parameter starts is an error, and `owned` is a name. -/
def conv : P (Option Conv) := do
  match ← peek, ← peek2 with
  | some (.ident "read"), _ => fail "`read` was removed; use `imm`"
  | some (.ident "imm"), _ => let _ ← next; pure (some .read)
  | some (.ident k), some (.ident _) =>
    let c? : Option Conv := match k with
      | "mut" => some .mutable
      | "var" => some .owned
      | "ref" => some .ref
      | "out" => some .out
      | "deinit" => some .deinit
      | _ => none
    if c?.isSome then let _ ← next
    pure c?
  | _, _ => pure none

/-- Reads the parameters of a function, up to `)`. `self` has the type
`selfTy`, when the function is a method of a struct. -/
def params (selfTy : Option Ty) : Nat → P (List Param)
  | 0 => fail "too many parameters"
  | n + 1 => do
    if ← acceptSym ")" then return []
    let c := (← conv).getD .read
    let x ← name
    if x == "_" then fail "expected a name" else pure ()
    let t ← if ← acceptSym ":" then ty n else
      match selfTy, x with
      | some t, "self" => pure t
      | _, _ => fail s!"the parameter `{x}` has no type"
    let p : Param := ⟨c, x, t⟩
    if ← acceptSym "," then pure (p :: (← params selfTy n)) else
      expectSym ")"
      pure [p]

/-- Reads the names of an origin, `[a, b]`, after its `[`. -/
def originNames : Nat → P (List Name)
  | 0 => fail "an origin too long"
  | n + 1 => do
    let x ← name
    if ← acceptSym "," then pure (x :: (← originNames n)) else
      expectSym "]"
      pure [x]

/-- Reads a function, from its `def`, with the type of `self` for a
method, and records it with the lines where its statements start, and with
the struct it belongs to, the line of its `def` and whether it declares
`raises`. -/
def funDecl (selfTy : Option Ty) (fuel : Nat) : P FunDecl := do
  modify fun s => { s with lines := [] }
  let line ← curLine
  let f ← if selfTy.isSome then memberName else name
  expectSym "("
  let ps ← params selfTy fuel
  let raises ← acceptKw "raises"
  let arrow ← acceptSym "->"
  let (origin, result) ← if arrow then
      if ← acceptKw "ref" then
        expectSym "["
        let os ← originNames fuel
        pure (some os, ← ty fuel)
      else pure (none, ← ty fuel)
    else pure (none, .noneType)
  if ps.countP (·.conv == .out) > 1 then
    fail "function may not have multiple 'out' arguments"
  if arrow && ps.any (·.conv == .out) then
    fail "functions must not declare both an 'out' argument and a return type"
  let body ← block fuel
  let fd : FunDecl := ⟨f, ps, result, body, origin⟩
  let owner := match selfTy with
    | some (.struct s) => some s
    | _ => none
  let d : Declared := ⟨owner, line, fd, raises⟩
  modify fun s => { s with bodies := (d, s.lines.reverse) :: s.bodies,
                           declared := d :: s.declared }
  pure fd

/-- Reads the conformances of a struct, after its `(`, and gives how its
values are copied, whether it is `TrivialRegisterPassable`, and the trait
names, in the order written. -/
def conformances : Nat → Copying → Bool → List Name → P (Copying × Bool × List Name)
  | 0, _, _, _ => fail "too many conformances"
  | n + 1, c, r, ns => do
    let t ← name
    let c' := match t, c with
      | "ImplicitlyCopyable", _ | "TrivialRegisterPassable", _ => Copying.implicit
      | "Copyable", .none => .explicit
      | _, c => c
    let r' := r || t == "TrivialRegisterPassable"
    if ← acceptSym "," then conformances n c' r' (t :: ns) else
      expectSym ")"
      pure (c', r', (t :: ns).reverse)

/-- The state `st` with the destructor of the struct `s` just recorded
given `self` alone as its parameter: the later passes check its body with
`self` alone in scope, whatever its parameters. -/
def PState.deinitScope (s : Name) (st : PState) : PState :=
  match st.bodies with
  | (d, ls) :: rest =>
    { st with bodies :=
        ({ d with decl := { d.decl with params := [⟨.deinit, "self", .struct s⟩] } }, ls) :: rest }
  | [] => st

/-- Reads the end of a field or a `pass` of a struct, where another
member on the same line, after a `;`, must be a field or `pass` too. -/
def memberEnd : P Unit := do
  if ← lineEnd then
    unless (← atKw "var") || (← atKw "pass") do fail "expected a field or `pass` after `;`"

/-- Reads the members of a struct up to the dedent that ends them: fields,
methods, `pass` and docstrings, and gives their order in the source after
the order `ms` of those before them. A string literal is a docstring only
alone on its line; anything after it is, as in the compiler, an error. A second `__init__` or
`__deinit__` replaces the first, and stands where it is written. -/
def members (s : Name) : Nat → StructDecl → List Member → P (StructDecl × List Member)
  | 0, _, _ => fail "a struct too long"
  | n + 1, sd, ms => do
    match ← peek with
    | some .dedent => let _ ← next; pure (sd, ms)
    | some .newline => let _ ← next; members s n sd ms
    | some (.str _) =>
      unless (← peek2) == some .newline do fail "bare expressions must not appear within structs"
      let _ ← next
      members s n sd ms
    | some (.ident "pass") => let _ ← next; memberEnd; members s n sd ms
    | some (.ident "var") =>
      let _ ← next
      let f ← name
      expectSym ":"
      let t ← ty n
      memberEnd
      members s n { sd with fields := sd.fields ++ [(f, t)] } (ms ++ [.field sd.fields.length])
    | some (.ident "fn") => fnRemoved
    | some (.ident "def") =>
      let _ ← next
      let fd ← funDecl (some (.struct s)) n
      match fd.name with
      | "__init__" =>
        members s n { sd with init := some fd, replacedInits := sd.replacedInits ++ sd.init.toList }
          (ms.filter (· != .init) ++ [.init])
      | "__deinit__" | "__del__" => do
        let decl := if fd.name == "__del__" then { fd with name := "__deinit__" } else fd
        modify (PState.deinitScope s)
        members s n { sd with deinit := some decl.body, replacedInits := sd.replacedInits ++ [decl] }
          (ms.filter (· != .deinit) ++ [.deinit])
      | _ => members s n { sd with methods := sd.methods ++ [fd] } (ms ++ [.method sd.methods.length])
    | _ => fail "expected a field or a method"

/-- Reads a struct, from its `struct`, with whether it is
`@fieldwise_init`, and gives the order of its members. -/
def structDecl (fieldwise : Bool) (fuel : Nat) : P (StructDecl × List Member) := do
  let s ← name
  let (copying, registerPassable, names) ←
    if ← acceptSym "(" then conformances fuel .none false [] else pure (.none, false, [])
  expectSym ":"
  expectNewline
  unless (← peek) == some .indent do fail "expected an indented struct body"
  let _ ← next
  let (sd, ms) ← members s fuel ⟨s, [], copying, fieldwise, none, none, [], [], registerPassable, names⟩ []
  -- The destructor declarations follow the initializers, in source order,
  -- so that the printer, which writes the one group at `__init__` and the
  -- other at the destructor, reads back the same list.
  pure ({ sd with replacedInits :=
      (sd.replacedInits.filter fun fd => fd.name != "__deinit__" && fd.name != "__del__") ++
      sd.deinitDecls }, ms)

/-- The program `prog` with the struct `sd`, whose members stand in the
order `ms`, declared after its other declarations. -/
def addStruct (prog : Program) (sd : StructDecl) (ms : List Member) : Program :=
  { prog with structs := prog.structs ++ [sd], order := prog.order ++ [.struct prog.structs.length ms] }

/-- The program `prog` with the function `fd` declared after its other
declarations. -/
def addFun (prog : Program) (fd : FunDecl) : Program :=
  { prog with funs := prog.funs ++ [fd], order := prog.order ++ [.func prog.funs.length] }

/-- Reads the declarations of a program up to the end of the file. -/
def decls : Nat → Program → P Program
  | 0, _ => fail "a program too long"
  | n + 1, prog => do
    match ← peek with
    | none => pure prog
    | some .newline => let _ ← next; decls n prog
    | some (.sym "@") =>
      let _ ← next
      let d ← name
      unless d == "fieldwise_init" do fail s!"unknown decorator @{d}"
      expectNewline
      if ← atKw "fn" then fnRemoved
      expectKw "struct"
      let (sd, ms) ← structDecl true n
      decls n (addStruct prog sd ms)
    | some (.ident "struct") =>
      let _ ← next
      let (sd, ms) ← structDecl false n
      decls n (addStruct prog sd ms)
    | some (.ident "fn") => fnRemoved
    | some (.ident "def") =>
      let _ ← next
      decls n (addFun prog (← funDecl none n))
    | _ => fail "expected a struct or a function"

/-- Parses the text of a `.mojo` file, before inference, and gives each
function, method, initializer and destructor in the order of the file, as
declared, with the lines where its statements start, in the order that a
walk of its body visits them, each statement before the statements it
holds. The builtin type names that the program's structs take are bound
to them (`bindBuiltinNames`), in the declarations it gives too. -/
def parseLines (source : String) :
    Except SyntaxError (Program × List (Declared × List Nat) × List Declared) := do
  let toks ← lex source
  let (raw, st) ← (decls (10 * toks.length + 100) { structs := [], funs := [] }).run
    ⟨toks, [], [], []⟩
  let prog := bindBuiltinNames raw
  pure (prog, st.bodies.reverse,
    st.declared.reverse.map fun d => { d with decl := FunDecl.bindBuiltin raw d.decl })

/-- Parses the text of a `.mojo` file, before inference. -/
def parseRaw (source : String) : Except SyntaxError Program := do
  pure (← parseLines source).1

end MojoGrimoire.Parse
