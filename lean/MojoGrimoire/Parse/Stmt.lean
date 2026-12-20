import MojoGrimoire.Parse.Block
import MojoGrimoire.Parse.FileScope

/-!
The parsing of functions, structs and programs, whose bodies are the
blocks of `MojoGrimoire.Parse.Block`.

Each function is recorded with the lines where its statements start, and
with its struct and the line of its `def`, for the check of the constructs
outside the subset (`MojoGrimoire.Parse.Subset`). A function or a method
declared with `fn`, which the compiler removed, is a syntax error, as the
compiler fails to parse it (#434). A parameter, a free function, a struct
or a field named `_` is also a syntax error. A method may have that name
(#406, #770).

A method's receiver may be written without a type: the struct is
its type. A struct's conformances are recorded in the order written,
for the check of their names (#435), and say how it is copied:
`ImplicitlyCopyable` implicitly, as `TrivialRegisterPassable`, which
implies it (#164); `Copyable` explicitly; and otherwise not at all.
`TrivialRegisterPassable` also makes it used by value (#217). A struct's
body may stand on the line of its `:`, fields and `pass` that `;` joins,
where a method is the compiler's "'def' statement must be on its own line"
(#925). As in the compiler, a struct's docstring is a string literal alone
on the first line of its body, which must hold a member besides it unless
the file ends after it (#980), and a field's is a string literal alone on
the line after the field, when no `;` ends the field; every other string
literal in a struct's body is "bare expressions must not appear within
structs" (#939).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- Reads an argument convention, if one is next. `imm` is the immutable
convention, which the checker calls `read`. As in the compiler, `read` where
a parameter starts is an error, and `owned` is a name. `mut`, `out` and
`deinit` where a parameter starts are conventions whatever follows them
(#78); `var` and `ref` are keywords. -/
def conv : P (Option Conv) := do
  match ← peek, ← peek2 with
  | some (.ident "read"), _ => fail "`read` was removed; use `imm`"
  | some (.ident "imm"), _ => let _ ← next; pure (some .read)
  | some (.ident "mut"), _ => let _ ← next; pure (some .mutable)
  | some (.ident "out"), _ => let _ ← next; pure (some .out)
  | some (.ident "deinit"), _ => let _ ← next; pure (some .deinit)
  | some (.ident k), some (.ident _) =>
    let c? : Option Conv := match k with
      | "var" => some .owned
      | "ref" => some .ref
      | _ => none
    if c?.isSome then let _ ← next
    pure c?
  | _, _ => pure none

/-- Reads parameters up to `)`. An ordinary method's first input may
omit its type, including after a leading `out` result. A later input
named `self` still needs a type. An initializer keeps its `out self`. -/
def params (selfTy : Option Ty) (init : Bool) : Nat → Bool → P (List Param)
  | 0, _ => fail "too many parameters"
  | n + 1, first => do
    if ← acceptSym ")" then return []
    let c := (← conv).getD .read
    let x ← nonDiscardName
    let receiver := first && !init && c != .out
    let t ← if ← acceptSym ":" then annotation n else
      match selfTy with
      | some t =>
        if receiver || (x == "self" && (init || c == .out)) then pure t
        else if !init && c != .out then pure Ty.unknown
        else fail s!"the parameter `{x}` has no type"
      | none => fail s!"the parameter `{x}` has no type"
    let p : Param := ⟨c, x, t⟩
    if ← acceptSym "," then
      pure (p :: (← withLocals [x] (params selfTy init n (first && c == .out))))
    else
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

/-- Reads the bounds of a type parameter after its `:`, traits joined by
`&`. -/
def bounds : Nat → P (List Name)
  | 0 => fail "a bound too long"
  | n + 1 => do
    let k ← name
    if ← acceptSym "&" then pure (k :: (← bounds n)) else pure [k]

/-- Reads the type parameters of a function after its `[`, each a name
with its bounds, if any, up to the `]` (#1333). -/
def typeParams : Nat → P (List (Name × List Name))
  | 0 => fail "a parameter list too long"
  | n + 1 => do
    let t ← name
    let bs ← if ← acceptSym ":" then bounds n else pure []
    if ← acceptSym "," then pure ((t, bs) :: (← typeParams n)) else
      expectSym "]"
      pure [(t, bs)]

/-- Reads a function, from its `def`, with the type of `self` for a
method, and records it with the lines where its statements start, and with
the struct it belongs to, the line of its `def` and whether it declares
`raises`. A function or a method may take type parameters, which it
leaves in the parser's state (`PState.typeParams`). -/
def funDecl (selfTy : Option Ty) (fuel : Nat) : P FunDecl := do
  modify fun s => { s with lines := [], nextRef := 0, typeParams := [] }
  let line ← curLine
  let f ← if selfTy.isSome then memberName else nonDiscardName
  if ← acceptSym "[" then
    let tps ← typeParams fuel
    modify fun s => { s with typeParams := tps }
  expectSym "("
  let ps ← params selfTy (f == "__init__") fuel true
  let names := ps.map (·.name)
  let raises ← acceptKw "raises"
  let arrow ← acceptSym "->"
  let (origin, result) ← if arrow then
      let origin ← if ← acceptKw "ref" then
          expectSym "["
          pure (some (← originNames fuel))
        else pure none
      -- A result starting with `lambda:` requires an expression after
      -- the colon. Report the first token of that expression (#1012).
      if (← atKw "lambda") && (← peek2) == some (.sym ":") then
        let _ ← next
        let _ ← next
        if (← peek) == some .newline then
          let _ ← next
          -- The final dedents and newline carry the line past EOF.
          if (← get).toks.all (fun t => t.tok == .dedent || t.tok == .newline) then
            throw ⟨(← curLine) - 1, "expected a lambda body"⟩
        fail "expected a lambda body"
      pure (origin, ← withLocals names (annotation fuel))
    else pure (none, .noneType)
  if ps.countP (·.conv == .out) > 1 then
    fail "function may not have multiple 'out' arguments"
  if arrow && ps.any (·.conv == .out) then
    fail "functions must not declare both an 'out' argument and a return type"
  let body ← withLocals names (withCtx (block true fuel))
  let fd : FunDecl := ⟨f, ps, result, body, origin, raises⟩
  let owner := match selfTy with
    | some (.struct s) => some s
    | _ => none
  let d : Declared := ⟨owner, line, fd, raises⟩
  modify fun s => { s with bodies := (d, s.lines.reverse) :: s.bodies,
                           declared := d :: s.declared }
  pure fd

/-- A nonempty composition of traits joined by `&`. Parentheses group
another composition. Accumulate names in reverse order, including across
groups, so that each name is added once (#862). -/
def traitComposition : Nat → List Name → P (List Name)
  | 0, _ => fail "too many conformances"
  | n + 1, ns => do
    let names ← if ← acceptSym "(" then do
        let group ← traitComposition n ns
        expectSym ")"
        pure group
      else pure ((← name) :: ns)
    if ← acceptSym "&" then traitComposition n names else pure names

/-- The conformances of a struct after its opening parenthesis. The outer
list may be empty or have a trailing comma. A comma separates compositions,
so it cannot stand for a missing operand of `&`. -/
def conformances : Nat → List Name → P (List Name)
  | 0, _ => fail "too many conformances"
  | n + 1, ns => do
    if ← acceptSym ")" then return ns.reverse
    let names ← traitComposition n ns
    if ← acceptSym "," then conformances n names else
      expectSym ")"
      pure names.reverse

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
member on the same line, after a `;`, must be a field or `pass` too, and
says whether one follows. -/
def memberEnd : P Bool := do
  let more ← lineEnd
  if more then
    unless (← atKw "var") || (← atKw "pass") do fail "expected a field or `pass` after `;`"
  pure more

/-- Reads a field or a `pass` of a struct, after the members `ms` of `sd`,
and, when `docs` holds, the field's docstring: a string literal alone on
the line after it, which leaves that line's end to `memberEnd` (#939). A
string literal there is a bare expression. -/
def simpleMember (docs : Bool) (n : Nat) (sd : StructDecl) (ms : List Member) :
    P (StructDecl × List Member) := do
  match ← peek with
  | some (.ident "pass") => let _ ← next; pure (sd, ms)
  | some (.ident "var") =>
    let _ ← next
    let f ← nonDiscardName
    expectSym ":"
    let t ← annotation n
    if docs then
      if let (some .newline, some (.str _), some .newline) := (← peek, ← peek2, ← peek3) then
        let _ ← next
        let _ ← next
    pure ({ sd with fields := sd.fields ++ [(f, t)] }, ms ++ [.field sd.fields.length])
  | some (.str _) => fail "bare expressions must not appear within structs"
  | _ => fail "expected a field or a method"

/-- Reads the members of a struct's body on the line of its `:`: fields and
`pass` that `;` joins (#925). -/
def lineMembers : Nat → StructDecl → List Member → P (StructDecl × List Member)
  | 0, _, _ => fail "a struct too long"
  | n + 1, sd, ms => do
    let (sd, ms) ← simpleMember false n sd ms
    if ← memberEnd then lineMembers n sd ms else pure (sd, ms)

/-- Reads the members of a struct up to the dedent that ends them: fields,
methods, `pass` and the fields' docstrings, and gives their order in the
source after the order `ms` of those before them. A second `__init__` or
`__deinit__` replaces the first, and stands where it is written. A
generic method's type parameters wait in `PState.memberGenerics`, under
`S.m`, unless a method of its name comes first. -/
def members (s : Name) : Nat → StructDecl → List Member → P (StructDecl × List Member)
  | 0, _, _ => fail "a struct too long"
  | n + 1, sd, ms => do
    match ← peek with
    | some .dedent => let _ ← next; pure (sd, ms)
    | some .newline => let _ ← next; members s n sd ms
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
      | _ =>
        let tps := (← get).typeParams
        unless tps.isEmpty || sd.methods.any (·.name == fd.name) do
          modify fun st => { st with memberGenerics := st.memberGenerics ++ [(s ++ "." ++ fd.name, tps)] }
        members s n { sd with methods := sd.methods ++ [fd] } (ms ++ [.method sd.methods.length])
    | _ =>
      let (sd, ms) ← simpleMember true n sd ms
      let _ ← memberEnd
      members s n sd ms

/-- Reads a struct, from its `struct`, with whether it is
`@fieldwise_init`, and gives the order of its members. Its body stands on
the lines after its `:`, where a string literal alone on the first line is
its docstring, or on the line of the `:` (#925, #939). A body that holds
only the docstring is "body must not be empty", unless the file ends after
it, and a `;` that starts the line after a docstring on the line of the
`:` stands where a member starts (`docstringOnly`, #980). -/
def structDecl (fieldwise : Bool) (fuel : Nat) : P (StructDecl × List Member) := do
  let s ← nonDiscardName
  let names ← if ← acceptSym "(" then conformances fuel [] else pure []
  let registerPassable := names.contains "TrivialRegisterPassable"
  let copying := if registerPassable || names.contains "ImplicitlyCopyable" then Copying.implicit
    else if names.contains "Copyable" then Copying.explicit else Copying.none
  expectSym ":"
  let empty : StructDecl := ⟨s, [], copying, fieldwise, none, none, [], [], registerPassable, names, false, [], false⟩
  let (sd, ms) ← withCtx do
    if (← peek) == some .newline then
      expectNewline
      let some (.indent col) ← peek | fail "expected an indented struct body"
      let _ ← next
      withBlock col do
        if ← atDocstring then
          unless ← docstringOnly false do let _ ← next
        members s fuel empty []
    else
      ownLine
      if ← docstringOnly true then pure (empty, [])
      else if ← atDocstring then
        let _ ← next
        let _ ← next
        fail "expected a field or `pass`"
      else lineMembers fuel empty []
  -- The destructor declarations follow the initializers, in source order,
  -- so that the printer, which writes the one group at `__init__` and the
  -- other at the destructor, reads back the same list.
  pure ({ sd with replacedInits :=
      (sd.replacedInits.filter fun fd => fd.name != "__deinit__" && fd.name != "__del__") ++
      sd.deinitDecls }, ms)

/-- Reads the members of the trait `k` up to the dedent that ends them:
its methods, each required when its body is `...`, `pass`, and fields,
which the checker rejects in a trait (#1333). -/
def traitMembers (k : Name) : Nat → StructDecl → List Member → P (StructDecl × List Member)
  | 0, _, _ => fail "a trait too long"
  | n + 1, sd, ms => do
    match ← peek with
    | some .dedent => let _ ← next; pure (sd, ms)
    | some .newline => let _ ← next; traitMembers k n sd ms
    | some (.ident "fn") => fnRemoved
    | some (.ident "def") =>
      let _ ← next
      modify fun s => { s with ellipsis := some false }
      let fd ← funDecl (some (.struct k)) n
      let required := (← get).ellipsis == some true
      modify fun s => { s with ellipsis := none }
      traitMembers k n
        { sd with methods := sd.methods ++ [fd],
                  required := if required then sd.required ++ [fd.name] else sd.required }
        (ms ++ [.method sd.methods.length])
    | _ =>
      let (sd, ms) ← simpleMember true n sd ms
      let _ ← memberEnd
      traitMembers k n sd ms

/-- Reads a trait, from its `trait`: its name, the traits it inherits,
written as a struct's conformances, and its indented body, which may start
with a docstring (#1333). -/
def traitDecl (fuel : Nat) : P (StructDecl × List Member) := do
  let k ← nonDiscardName
  let parents ← if ← acceptSym "(" then conformances fuel [] else pure []
  expectSym ":"
  let empty : StructDecl :=
    { name := k, fields := [], copying := .none, fieldwiseInit := false, init := none,
      deinit := none, methods := [], conformances := parents, trait := true }
  withCtx do
    expectNewline
    let some (.indent col) ← peek | fail "expected an indented trait body"
    let _ ← next
    withBlock col do
      if ← atDocstring then
        unless ← docstringOnly false do let _ ← next
      traitMembers k fuel empty []

/-- The program `prog` with the struct `sd`, whose members stand in the
order `ms`, declared after its other declarations, and with the type
parameters `gs` of its generic methods. -/
def addStruct (prog : Program) (sd : StructDecl) (ms : List Member)
    (gs : List (Name × List (Name × List Name)) := []) : Program :=
  { prog with structs := prog.structs ++ [sd], order := prog.order ++ [.struct prog.structs.length ms],
              generics := prog.generics ++ gs }

/-- The type parameters of the generic methods of the struct just read,
which it takes out of the parser's state. -/
def takeMemberGenerics : P (List (Name × List (Name × List Name))) := do
  let gs := (← get).memberGenerics
  modify fun s => { s with memberGenerics := [] }
  pure gs

/-- The program `prog` with the function `fd` declared after its other
declarations, and with its type parameters `tps`, if any, unless a
function of its name comes first. -/
def addFun (prog : Program) (fd : FunDecl) (tps : List (Name × List Name) := []) : Program :=
  { prog with funs := prog.funs ++ [fd], order := prog.order ++ [.func prog.funs.length],
              generics := if tps.isEmpty || prog.funs.any (·.name == fd.name) then prog.generics
                else prog.generics ++ [(fd.name, tps)] }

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
      decls n (addStruct prog sd ms (← takeMemberGenerics))
    | some (.ident "struct") =>
      let _ ← next
      let (sd, ms) ← structDecl false n
      decls n (addStruct prog sd ms (← takeMemberGenerics))
    | some (.ident "trait") =>
      let _ ← next
      let (sd, ms) ← traitDecl n
      decls n (addStruct prog sd ms (← takeMemberGenerics))
    | some (.ident "fn") => fnRemoved
    | some (.ident "def") =>
      let _ ← next
      let fd ← funDecl none n
      decls n (addFun prog fd (← get).typeParams)
    | _ => fail "expected a struct or a function"

/-- Parses the text of a `.mojo` file, before inference, and gives each
function, method, initializer and destructor in the order of the file, as
declared, with the lines where its statements start, in the order that a
walk of its body visits them, each statement before the statements it
holds. The builtin type names that the program's structs take are bound
to them (`bindBuiltinNames`), in the declarations it gives too. An error
of the file comes first (`firstFileError`), and then the earlier of the
first error of a declaration and the first dedent to no enclosing
indentation, the latter when both are on one line. -/
def parseLines (source : String) :
    Except SyntaxError (Program × List (Declared × List Nat) × List Declared) := do
  let lexed := lexAll source
  if let some e := firstFileError lexed then throw e
  let toks := lexed.tokens
  let parsed := (decls (10 * toks.length + 100) { structs := [], funs := [] }).run
    { toks, lines := [], bodies := [] }
  if let some layout := lexed.layoutError then
    if let .error e := parsed then
      if e.line < layout.line then throw e
    throw layout
  let (raw, st) ← parsed
  let prog := bindBuiltinNames raw
  pure (prog, st.bodies.reverse,
    st.declared.reverse.map fun d => { d with decl := FunDecl.bindBuiltin raw d.decl })

/-- Parses the text of a `.mojo` file, before inference. -/
def parseRaw (source : String) : Except SyntaxError Program := do
  pure (← parseLines source).1

end MojoGrimoire.Parse
