import MojoGrimoire.Core.LibraryExtension
import MojoGrimoire.Parse.HeldStructs
import MojoGrimoire.Parse.StaticSpans
import MojoGrimoire.Parse.EllipsisValues
import MojoGrimoire.Parse.StructMembers
import MojoGrimoire.Parse.FunDecl
import MojoGrimoire.Parse.SmallCalls
import MojoGrimoire.Parse.SortClosures
import MojoGrimoire.Parse.FileScope
import MojoGrimoire.Parse.LockSource
import MojoGrimoire.Parse.OriginMembers
import MojoGrimoire.Parse.SuiteTokens
import MojoGrimoire.Parse.Vectorize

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
for the check of their names (#435), with those that it opts out of
(`traitEntry`, #2051), and say how it is copied:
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

/-- The signature in brackets of the type parameters `tps`. -/
def plainSig (tps : List (Name × List Name)) : CtSig :=
  { params := tps.map fun (x, bs) => { name := x, bounds := bs } }

/-- Records the decorators `ds` of what the key `s` names, a struct, a trait or a case. -/
def addDecorators (s : Name) (ds : List Decorator) : P Unit :=
  unless ds.isEmpty do modify fun st => { st with decorators := st.decorators ++ [(s, ds)] }

/-- Reads the members of a struct up to the dedent that ends them: fields,
methods, `pass` and the fields' docstrings, and gives their order in the
source after the order `ms` of those before them. A second `__deinit__`
replaces the first, and stands where it is written. All the initializers of a
struct stand where the first one is written, as overloads do. A
generic method's type parameters wait in `PState.memberGenerics`, under
`S.m`, and go to `PState.signatures` when a method of its name comes first, as
an initializer's do at once. A method after
`@staticmethod` is static, and an initializer after `@implicit` a conversion
(`methodDecorators`); `@staticmethod` says nothing of an initializer. -/
def members (s : Name) : Nat → StructDecl → List Member → P (StructDecl × List Member)
  | 0, _, _ => fail "a struct too long"
  | n + 1, sd, ms => do
    match ← peek with
    | some .dedent => let _ ← next; pure (sd, ms)
    | some .newline => let _ ← next; members s n sd ms
    | some (.ident "fn") => fnRemoved
    | some (.ident "comptime") =>
      let _ ← next
      constDecl (some s) ms.length n
      expectNewline
      members s n sd ms
    | some (.sym "@") | some (.ident "def") =>
      let ds ← methodDecorators n
      unless ← acceptKw "def" do
        if let (some t, true) := ((← get).caseType, ← atKw "case") then
          addDecorators (caseKey s t.cases.length) (ds.all.map (·.2))
          return ← members s n sd ms
        valueDecorators (some s) ds.all
        return ← members s n sd ms
      let fd ← funDecl (some (← selfType s)) n ds.others
      let sd := if ← convertsBy ds.implicit fd then
          { sd with implicitInits := sd.implicitInits ++ [sd.earlierInits.length + sd.init.toList.length] } else sd
      if ds.static then markStatic
      let sd := if ds.static && !initName fd.name then { sd with statics := sd.statics ++ [sd.nextName fd.name] } else sd
      match fd.name with
      | "__init__" =>
        let tps := (← get).typeParams
        unless tps.isEmpty do addSignature (signatureKey (some s) "__init__" (sd.earlierInits.length + sd.init.toList.length)) (plainSig tps)
        members s n { sd with init := some fd, replacedInits := sd.replacedInits ++ sd.init.toList }
          (if ms.contains .init then ms else ms ++ [.init])
      | "__deinit__" | "__del__" => do
        let decl := if fd.name == "__del__" then { fd with name := "__deinit__" } else fd
        modify (PState.deinitScope s)
        members s n { sd with deinit := some decl.body, replacedInits := sd.replacedInits ++ [decl] }
          (ms.filter (· != .deinit) ++ [.deinit])
      | _ =>
        let tps := (← get).typeParams
        let again := sd.methods.countP (·.name == fd.name)
        if again > 0 then addSignature (signatureKey (some s) fd.name again) (plainSig tps)
        else unless tps.isEmpty do
          modify fun st => { st with memberGenerics := st.memberGenerics ++ [(s ++ "." ++ fd.name, tps)] }
        members s n { sd with methods := sd.methods ++ [fd] } (ms ++ [.method sd.methods.length])
    | _ =>
      let (sd, ms) ← simpleMember true n sd ms
      let _ ← memberEnd
      members s n sd ms

/-- Reads a struct, from its `struct`, with whether it is
`@fieldwise_init` and its other decorators, and gives the order of its
members. Its body stands on the lines after its `:`, where a string literal alone on the first line is
its docstring, or on the line of the `:` (#925, #939). A body that holds
only the docstring is "body must not be empty", unless the file ends after
it (`docstringOnly`, #980). -/
def structDecl (fieldwise : Bool) (fuel : Nat) (ds : List Decorator := []) : P (StructDecl × List Member) := do
  let s ← nonDiscardName
  modify fun st => { st with caseType := st.caseType.map ({ · with name := s }) }
  let params ← if ← acceptSym "[" then do pure (markInferred (← ctParams fuel .either)) else pure []
  addDecorators s (ds.map (·.knowing (params.map (·.name))))
  let (names, conditions) ← if ← acceptSym "(" then structConformances fuel (params.map (·.name)) else pure ([], [])
  let slots := ((← get).heldStructs.lookup s).getD []
  let own := slots.filterMap fun p => p.kind.map ("Self." ++ p.name, ·)
  let params := if own.isEmpty then params else params.filter fun p => slots.any fun q => q.name == p.name && q.kind.isNone
  modify fun st => { st with ownStruct := s, ownOrigins := own, originParams := own, markers := st.markers ++
    if own.isEmpty then [] else [(s, { refs := own.map fun (o, k) => (o, [paramPlace o k]) })] }
  addSignature s { params, claims := ← ctClaims fuel, conditions }
  let registerPassable := names.contains "TrivialRegisterPassable"
  let copying := if registerPassable || names.contains "ImplicitlyCopyable" then Copying.implicit
    else if names.contains "Copyable" then Copying.explicit else Copying.none
  expectSym ":"
  let empty : StructDecl := ⟨s, [], copying, fieldwise, none, none, [], [], registerPassable, names, false, [], false, [], []⟩
  let (sd, ms) ← do
    if (← peek) == some .newline then
      expectNewline
      if ← atEnd then return (empty, [])
      let some (.indent _) ← peek | failBefore emptyBody
      let _ ← next
      if ← atDocstring then
        unless ← docstringOnly false do let _ ← next
      checkMembers false
      members s fuel empty []
    else
      ownLine
      if ← docstringOnly true then pure (empty, [])
      else if ← atDocstring then
        let _ ← next
        let _ ← next
        fail "expected a field or `pass`"
      else
        checkMembers true
        lineMembers fuel empty []
  modify fun st => { st with ownOrigins := [], originParams := [] }
  -- The destructor declarations follow the initializers, in source order,
  -- so that the printer, which writes the one group at `__init__` and the
  -- other at the destructor, reads back the same list.
  modify fun st => { st with caseTypes := st.caseTypes ++ st.caseType.toList, caseType := none }
  pure ({ sd with replacedInits :=
      (sd.replacedInits.filter fun fd => fd.name != "__deinit__" && fd.name != "__del__") ++
      sd.deinitDecls }, ms)

/-- Reads the members of the trait `k` up to the dedent that ends them:
its methods, each required when its body is `...`, `pass`, and fields,
which the checker rejects in a trait (#1333). The type parameters of a method
are part of its signature in brackets (#2057). -/
def traitMembers (k : Name) : Nat → StructDecl → List Member → P (StructDecl × List Member)
  | 0, _, _ => fail "a trait too long"
  | n + 1, sd, ms => do
    match ← peek with
    | some .dedent => let _ ← next; pure (sd, ms)
    | some .newline => let _ ← next; traitMembers k n sd ms
    | some (.ident "fn") => fnRemoved
    | some (.ident "comptime") =>
      let _ ← next
      constDecl (some k) ms.length n (required := false)
      expectNewline
      traitMembers k n sd ms
    | some (.sym "@") | some (.ident "def") =>
      let ds ← methodDecorators n
      unless ← acceptKw "def" do
        valueDecorators (some k) ds.all
        return ← traitMembers k n sd ms
      modify fun s => { s with ellipsis := some false }
      let named := namesOwnSelf k (← get).toks
      let fd ← funDecl (some (.struct k)) n ds.others
      -- The name of the trait is no type of `self`, as `Self` is.
      let fd := if named then { fd with params := fd.params.modifyHead ({ · with ty := .int }) } else fd
      let _ ← convertsBy ds.implicit fd
      addSignature (signatureKey (some k) fd.name (sd.methods.countP (·.name == fd.name))) (plainSig (← get).typeParams)
      let required := (← get).ellipsis == some true
      modify fun s => { s with ellipsis := none }
      if ds.static then markStatic
      traitMembers k n
        { sd with methods := sd.methods ++ [fd],
                  required := if required then sd.required ++ [fd.name] else sd.required,
                  statics := if ds.static then sd.statics ++ [sd.nextName fd.name] else sd.statics }
        (ms ++ [.method sd.methods.length])
    | _ =>
      let (sd, ms) ← simpleMember true n sd ms
      let _ ← memberEnd
      traitMembers k n sd ms

/-- Reads a trait, from its `trait`: its name, the traits it inherits,
written as a struct's conformances, and its indented body, which may start
with a docstring (#1333). -/
def traitDecl (fuel : Nat) (ds : List Decorator := []) : P (StructDecl × List Member) := do
  let k ← nonDiscardName
  addDecorators k ds
  let (parents, conditions) ← if ← acceptSym "(" then conformances fuel [] [] else pure ([], [])
  unless conditions.isEmpty do fail "expected `)`"
  expectSym ":"
  if ← acceptKw "pass" then
    expectNewline
    return ({ name := k, fields := [], copying := .none, fieldwiseInit := false, init := none,
              deinit := none, methods := [], conformances := parents, trait := true }, [])
  let empty : StructDecl :=
    { name := k, fields := [], copying := .none, fieldwiseInit := false, init := none,
      deinit := none, methods := [], conformances := parents, trait := true }
  expectNewline
  if ← atEnd then return (empty, [])
  let some (.indent _) ← peek | failBefore emptyBody
  let _ ← next
  if ← atDocstring then
    unless ← docstringOnly false do let _ ← next
  checkMembers false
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
declarations, and with its type parameters `tps`, if any: those of the first
function of its name stand in `generics`. -/
def addFun (prog : Program) (fd : FunDecl) (tps : List (Name × List Name) := []) : Program :=
  let again := prog.funs.countP (·.name == fd.name)
  { prog with funs := prog.funs ++ [fd], order := prog.order ++ [.func prog.funs.length],
              generics := if tps.isEmpty || again > 0 then prog.generics else prog.generics ++ [(fd.name, tps)]
              signatures := if tps.isEmpty || again == 0 then prog.signatures else
                prog.signatures ++ [(signatureKey none fd.name again, plainSig tps)] }

/-- Reads a declaration at file scope, with the decorators before it, and adds
it to the program `prog`. -/
def declaration (n : Nat) (prog : Program) : P Program := do
  let all ← decorators n
  let ds := all.map (·.2)
  match ← peek with
  | some (.ident "struct") =>
    let _ ← next
    let (made, ds) := takeDecorator (·.name == "fieldwise_init") ds
    let implicit := made.any (·.args.isSome)
    let (sd, ms) ← structDecl made.isSome n ds
    checkFieldwise all
    let sd := if implicit then
        { sd with implicitInits := sd.implicitInits ++ [sd.earlierInits.length + sd.init.toList.length] } else sd
    return addStruct prog sd ms (← takeMemberGenerics)
  | some (.ident "enum") | some (.ident "union") =>
    let union := (← next) == .ident "union"
    modify fun st => { st with caseType := some { name := "", union } }
    let (sd, ms) ← structDecl false n ds
    return addStruct prog sd ms (← takeMemberGenerics)
  | some (.ident "trait") =>
    let _ ← next
    let (sd, ms) ← traitDecl n ds
    return addStruct prog sd ms (← takeMemberGenerics)
  | some (.ident "fn") => fnRemoved
  | some (.ident "def") =>
    refuseExpressions all
    let _ ← next
    let fd ← funDecl none n ds
    return addFun prog fd (← get).typeParams
  | some (.ident "comptime") =>
    valueDecorators none all
    let _ ← next
    constDecl none prog.order.length n
    let _ ← lineEnd
    return prog
  | _ => fail "expected a struct or a function"

/-- Reads the declarations of a program up to the end of the file. -/
def decls : Nat → Program → P Program
  | 0, _ => fail "a program too long"
  | n + 1, prog => do
    match ← peek with
    | none =>
      let st ← get
      let prog := (importedTwice prog st.imports).elim prog (addStruct prog · [])
      let declared (x : Name) := prog.structs.any (·.name == x) || prog.funs.any (·.name == x)
      pure { prog with
        defaults := st.defaults, markers := st.markers, signatures := prog.signatures ++ st.signatures
        constants := st.constants.filter fun c => !(c.isForeign && declared c.name)
        decorators := st.decorators
        imported := ((["Variant", "Atomic", "DictKeyError", "EmptyOptionalError", "Ordering", "fence", defaultHasher, hashBuilder] ++ importedFunctions ++ memoryFunctions ++ layoutFunctions ++ importedOwners ++
            foreignTextName :: templateTrait :: errorNames).filter fun f => st.imports.contains f && !declared f) ++
          opaqueImports st.imports declared
        cases := st.caseTypes }
    | some .newline => let _ ← next; decls n prog
    | some (.ident "pass") | some (.ident "break") | some (.ident "continue") | some (.sym "...") =>
      unless bareLine (← get).toks do fail "expected a struct or a function"
      modify fun st => { st with toks := st.toks.dropWhile (·.tok != .newline) }
      decls n prog
    | some (.ident "from") => importLine n; decls n prog
    | _ => decls n (← declaration n prog)

/-- The struct of the library that a file with `imports` has and that has an origin parameter: what a
library that a program opened gives (#2506). -/
def libraryHeld (imports : List Name) : List (Name × List HeldSlot) :=
  let slots : List HeldSlot := [⟨"ReturnType", none, .either⟩, ⟨"origin", some .reading, .either⟩]
  if imports.contains openedFunction then [(openedFunction, slots)] else []

/-- Parses the tokens `toks` of a program, before inference, and gives each
function, method, initializer and destructor in the order of the file, as
declared, with the lines where its statements start, in the order that a
walk of its body visits them, each statement before the statements it
holds. The builtin type names that the program's structs take are bound
to them (`bindBuiltinNames`), in the declarations it gives too. -/
def parseTokens (toks : List Token) :
    Except SyntaxError (Program × List (Declared × List Nat) × List Declared) := do
  let toks := withEllipsisValues (setCalls (withoutOrigins (staticSpans toks)))
  let imports := importsOf toks
  let toks := smallCalls imports (closureSorts toks)
  let (raw, st) ← (decls (10 * toks.length + 100) { structs := [], funs := [] }).run
    { toks := withUnknownTypes imports (withConstants imports (← vectorizeTokens imports (← suiteTokens imports (afterModuleDocstring toks)))), lines := [], bodies := [], imports
      structs := structNames imports toks, noTraits := namesNoTraits toks, originNames := originConstants (toks.map (·.tok))
      ownCast := (toks.zip (toks.drop 1)).any fun (a, b) => a.tok == .ident "def" && b.tok == .ident "cast"
      heldStructs := heldStructsIn (toks.map (·.tok)) ++ lockSlots imports ++ libraryHeld imports
      extended := (toks.zip (toks.drop 1)).filterMap fun (a, b) => match a.tok, b.tok with
        | .ident "def", .ident x | .ident "comptime", .ident x => extendedBy? x
        | _, _ => none }
  let prog := bindBuiltinNames raw
  pure (withBuildImports toks prog, st.bodies.reverse,
    st.declared.reverse.map fun d => { d with decl := FunDecl.bindBuiltin raw d.decl })

/-- Parses the text of a `.mojo` file, before inference, as `parseTokens`
does its tokens. An error of the file comes first (`firstFileError`). -/
def parseLines (source : String) :
    Except SyntaxError (Program × List (Declared × List Nat) × List Declared) := do
  let lexed := lexAll source
  if let some e := firstFileError lexed then throw e
  parseTokens lexed.tokens

/-- Parses the text of a `.mojo` file, before inference. -/
def parseRaw (source : String) : Except SyntaxError Program := do
  pure (← parseLines source).1

end MojoGrimoire.Parse
