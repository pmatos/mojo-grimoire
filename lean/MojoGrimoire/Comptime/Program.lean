import MojoGrimoire.Core.HelperNames
import MojoGrimoire.Comptime.Block
import MojoGrimoire.Comptime.SeenMembers
import MojoGrimoire.Comptime.FreeMembers
import MojoGrimoire.Comptime.IteratorTrait
import MojoGrimoire.Comptime.Signatures
import MojoGrimoire.Comptime.ExpectedConstants
import MojoGrimoire.Comptime.Made
import MojoGrimoire.Comptime.TypeStep
import MojoGrimoire.Comptime.OpenChecks
import MojoGrimoire.Comptime.Opened
import MojoGrimoire.Check.Instantiate

/-!
A program with compile-time code as the program without it that runs: its
functions and structs that `main` or an exported function reaches, each as many
times as it has values of its parameters (`tests/sweep/comptime/README.md`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The parts of the pass, `fuel` levels deep. -/
def reader : Nat → Reader
  | 0 =>
    let deep {α : Type} : M α := outside "compile-time code too deeply nested"
    { expr := fun _ _ => deep, place := fun _ _ => deep, ty := fun _ _ => deep
      meaning := fun _ _ _ => deep, known := fun _ _ => deep, block := fun _ _ => deep }
  | n + 1 =>
    { expr := fun sc e => caught (do
        let e ← libraryMembers (reader n) sc (← seenMembers (reader n) sc e)
        if let some e ← refuseUnproven (reader n) sc e then return e
        if let some e ← freeMembers (reader n) sc e then return e
        noteLookups (reader n) sc e
        let e ← closureCall (reader n) sc e
        keepExpected (reader n) sc e
        readValue sc (← madeLast (reader n) sc e (← withHeld sc (← withMutClosures (← exprStep (reader n) sc e))))) fun e => return .call (← marked e) []
      place := fun sc p => do placeStep (reader n) sc (← seenPlace (reader n) sc p)
      ty := fun sc t => caught (do noteTypes (reader n) sc t; refuseKeys sc (← tyStep (reader n) sc t)) fun e => return .struct (← marked e)
      wrong := errorOf
      typeError := fun k => openTypeError? (reader n) k
      needed := fun e => readNeeded (reader n) e
      meaning := fun sc t e => do
        let e ← libraryMembers (reader n) sc (← seenMembers (reader n) sc e)
        noteLookups (reader n) sc e
        meaningStep (reader n) sc t e
      known := fun sc p => do knownStep (reader n) sc (← libraryPlace (reader n) sc p)
      block := fun sc ss => do
        if (← get).checking then do pure ((← markClaims sc) ++ (← declaredBlock (reader n) sc (← withRepeats (← blockNames sc) ss))) else blockStep (reader n) sc ss }

/-- The levels of the pass. -/
def readerFuel : Nat := 20000

/-- The declaration of the trait `tr` as a program without compile-time code
holds it: its methods whose signatures hold such code are left out
(`openMethods`). -/
def plainTrait (p : Program) (tr : StructDecl) : StructDecl :=
  let open_ := (openMethods p tr).map (·.2.1)
  let kept := (tr.withStatics.zipIdx.filter fun (_, k) => !open_.contains k).map (·.1)
  let methods := kept.map fun (fd, _) => { fd with body := if tr.requires fd then fd.body else stubBody }
  { tr with methods, statics := staticNames kept, required := tr.required.filter fun m => methods.any (·.name == m) }

/-- Reads the exported function or method at the place `w`, whether or not
`main` reaches it (#1819). One of a struct with parameters is none. -/
def requestExported (r : Reader) (w : Name) : M Unit := do
  match (baseName w).splitOn "." with
  | [f] => requestPlain r f
  | [s, m] =>
    if (signature? (← get).source s).isNone then
      let x ← requestStruct r s []
      callMethod r x m
  | _ => pure ()

/-- The structs without parameters that the methods of the traits of `p` name in their
signatures, which the program holds with those traits. -/
def traitTypes (p : Program) : List Name :=
  let named := ((p.structs.filter (·.trait)).flatMap (·.methods)).flatMap fun fd =>
    (fd.result :: fd.params.map (·.ty)).filterMap fun | .struct s => some s | _ => none
  (named.eraseDups.filter fun s => (findStruct p s).any fun sd => !sd.trait && (signature? p s).isNone)

/-- Reads the bodies that wait, the next one first. Where one is rejected, an error that `earlier`
finds in the bodies read before it comes first. -/
def drain (r : Reader) (earlier : Program → Option Rejection) : Nat → M Unit
  | 0 => outside "a program that never stops growing"
  | n + 1 => do
    let st ← get
    let t :: rest := st.pending | return
    let st := { st with pending := rest }
    match (readTask r t).run st with
    | .error (.rejected e) => throw (.rejected ((earlier st.out).getD e))
    | .error stop => throw stop
    | .ok ((), st) => set st
    drain r earlier n

/-- The program that runs, from the functions that `main` reaches and those
that the program exports. `earlier` finds an error in the bodies read so far (`drain`). -/
def reached (r : Reader) (earlier : Program → Option Rejection) : M Program := do
  let source := (← get).source
  modify fun st => { st with out :=
    { structs := (source.structs.filter (·.trait)).map (plainTrait source), funs := [], mark := source.mark
      modules := source.modules, shown := source.shown, imported := importedByLanes source.imported, cases := source.cases
      decorators := source.decorators.filter fun (_, ds) => ds.any (·.name == extendsDecorator) } }
  modify fun st => { st with out := { st.out with markers := traitMethodMarkers source } }
  -- Inference writes the calls that a `print` to a file stands for, also in what is computed.
  for f in inferredCalls do if source.funs.any (·.name == f) then requestPlain r f
  if source.structs.any (·.name == outputName) then let _ ← requestStruct r outputName []
  drain r earlier 1000000
  requestPlain r "main"
  -- Inference writes the call that `e.get_stack_trace()` stands for.
  if source.funs.any (·.name == "$stackTrace") then requestPlain r "$stackTrace"
  -- Inference writes calls of these where inline MLIR stands (#2505).
  if source.structs.any (·.name == otherMlirName) then
    for s in [machineIndexName, otherMlirName, heldIndexName] do let _ ← requestStruct r s []
    for f in [indexValueName, heldValueName] do requestPlain r f
  drain r earlier 1000000
  for (w, _) in exports source do requestExported r w
  -- An assert may hold a place whose type the program does not name.
  let places := if source.structs.any (·.name == hiddenLocation) then [hiddenLocation] else []
  for s in traitTypes source ++ places do let _ ← requestStruct r s []
  drain r earlier 1000000
  settleConversions r [] (drain r earlier 1000000) roundLimit
  pure (← get).out

/-- The program with `StaticString` for `StringLiteral` as the type of a
parameter in brackets. The value of either is a literal of the program. -/
def withLiteralTexts (p : Program) : Program :=
  if p.structs.any (·.name == "StringLiteral") then p else
  let text (bounds : List Name) := if bounds == ["StringLiteral"] then ["StaticString"] else bounds
  { p with
    generics := p.generics.map fun (k, ps) => (k, ps.map fun (x, bounds) => (x, text bounds))
    signatures := p.signatures.map fun (k, sig) =>
      (k, { sig with params := sig.params.map fun q => { q with bounds := text q.bounds } }) }

/-- The program `p`, in which a writer whose type is a type parameter with the bound
`Writer` is one of any type (`writesToAny`): each instance of the function
counts the bytes of a text before it writes them (#2056). -/
def withAnyWriters (p : Program) : Program :=
  let one (owner : Option Name) (fd : FunDecl) : FunDecl :=
    let sig := (signature? p (signatureKey owner fd.name 0)).getD {}
    let types := (sig.params.filter (·.bounds.contains "Writer")).map fun q => Ty.struct q.name
    let writers := (fd.params.filter (types.contains ·.ty)).map (·.name)
    if writers.isEmpty then fd else FunDecl.mapIn id (writesToAny writers) fd
  { p with
    funs := p.funs.map (one none)
    structs := p.structs.map fun sd => if sd.trait then sd else { sd with methods := sd.methods.map (one (some sd.name)) } }

/-- The program `p` where the conformances of each struct and trait name traits:
a constant of the file that combines some stands for these, and another one
for its value, which is an error there (`spelledName`). A struct with parameters,
which is no trait, is kept as one without its arguments. -/
def withNamedTraits (p : Program) : Program :=
  let bare (own k : Name) : Name :=
    if k != own && (findStruct p k).any (!·.trait) && (signature? p k).any (!·.params.isEmpty) then spelledName listedTypeMark [k] "" else
    match p.constants.find? fun c => c.owner.isNone && c.name == k && c.sig.params.isEmpty with
    | some { value := some (.place (.var x)), .. } => spelledName listedTypeMark [x] k
    | some _ => spelledName valueMark [] k
    | none => k
  { p with structs := p.structs.map fun sd =>
      let sd := { sd with conformances := sd.conformances.flatMap fun k => (traitsIn p 100 (.place (.var k))).getD [bare sd.name k] }
      { sd with copying := inheritedCopying sd [sd], registerPassable := inheritsTrivial sd [sd] } }

/-- The traits of the library that a loop asks for, each with the constant and the
method that it requires of a struct (#2047). -/
def iterationTraits : List (Name × Name × Name) :=
  [("Iterable", "IteratorType", "__iter__"), ("IterableOwned", "IteratorOwnedType", "__iter__"),
   ("Iterator", "Element", "__next__")]

/-- What `bracesForGenerics` puts for a call that has braces for a generic function. -/
def bracedMark : Name := "$bracedArgument"

/-- Whether a function or a method of the program `p` calls a generic function with braces, `{e}` or `{k: v}`, in an
argument. Those that are for a type parameter tell what it is (#1917). -/
def bracesForGenerics (p : Program) : Bool :=
  let braced (names : List Name) := names.any fun f => f == setCall || f == dictCall
  let generic (f : Name) := (p.generics.lookup f).isSome
  let marked (e : Expr) := match e with
    | .call f args => if generic f && braced (Expr.listCallNames args) then .call bracedMark [] else e
    | _ => e
  let has (fd : FunDecl) :=
    let names := Stmt.blockCallNames fd.body
    braced names && names.any generic && (Stmt.blockCallNames (Stmt.blockMapIn id marked fd.body)).contains bracedMark
  !p.generics.isEmpty && (p.funs.any has || p.structs.any fun sd => (sd.init.toList ++ sd.replacedInits ++ sd.methods).any has)

/-- Whether the program declares a constant, a parameter in brackets that
is no plain type parameter bounded by traits, a type with cases and
parameters, an argument whose type leaves
parameters open, a method with type parameters, a function with type
parameters among several of its name, or a default value that
must be computed, a type parameter bounded by `Iterator`, or a struct that conforms to one of `iterationTraits`. So
does one with a trait with an initializer, with a default method, whose body is
checked for any type that has the trait, or with a method of a type such as
`List[Self]`, and one with a declaration or a type parameter two of whose traits
have a method of one name or ask for an initializer that takes nothing, or with braces for a generic function
(`bracesForGenerics`), or with a trait for the managers of a `with` beside a
struct with several `__exit__` (`toldExit`). -/
def usesComptime (p : Program) : Bool :=
  -- What a use sees of a struct is told by the types (`seenName`).
  if !p.mark.isEmpty && !p.decorators.isEmpty && !p.extensions.isEmpty then true else
  -- The text of a helper of the library has parameters in brackets (#2053).
  if p.imported.any helperNames.contains then true else
  -- A question about the build has an answer at compile time (#1947).
  if p.imported.any (buildFunctions ++ machineFunctions ++ smallNames.map (·.1)).contains then true else
  -- These functions have values in brackets (`bracketCall?`, #1906).
  if p.imported.any (bitFunctions ++ adviceFunctions).contains then true else
  if p.structs.any isLibraryDType then true else
  if p.cases.any fun t => (signature? p t.name).isSome then true else
  let twice (sd : StructDecl) := !((conformedTraits p sd).flatMap fun tr => (tr.methods.map (·.name)).eraseDups).Nodup
  let isTrait (k : Name) := preludeTraits.contains k || p.structs.any fun sd => sd.trait && sd.name == k
  let exits (sd : StructDecl) := sd.methods.countP (·.name == "__exit__")
  p.structs.any (fun sd => sd.trait && exits sd > 0) && p.structs.any (fun sd => !sd.trait && exits sd > 1) ||
  !p.constants.isEmpty || boundsIterator p || p.structs.any (·.conformances.any fun k => iterationTraits.any (·.1 == k)) || takesOpen p ||
    !p.signatures.isEmpty || bracesForGenerics p ||
    p.defaults.any (computedDefault p) || p.structs.any twice ||
    (p.structs.any fun sd => sd.trait && sd.methods.any fun fd =>
      fd.name == "__init__" || !sd.requires fd || !plainSignature fd) ||
    p.generics.any fun (key, tps) =>
      key.contains '.' || p.funs.countP (·.name == key) > 1 || tps.any fun (_, bs) => bs.isEmpty || !bs.all isTrait ||
        (boundNames p (p.structs.length + 1) bs).contains "Defaultable" ||
        twice { name := "", fields := [], copying := .none, fieldwiseInit := false, init := none, deinit := none
                methods := [], conformances := bs }

/-- The rejection of the program `prog`, some of whose default values stand for
the errors `marks` (`defaultValue`), if a call uses one of these. -/
def usedMark (prog : Program) (marks : List (Name × CheckError)) : Option Rejection :=
  if marks.isEmpty then none else
  let prog := inferRaw prog
  let fds := prog.funs ++ prog.structs.flatMap fun sd =>
    sd.init.toList ++ sd.replacedInits ++ sd.methods ++ (sd.deinit.map (deinitDecl sd.name)).toList
  fds.findSome? fun fd => (Stmt.blockCallNames fd.body).findSome? fun x =>
    (marks.lookup x).map fun e => ⟨fd.name, e⟩

end MojoGrimoire.Comptime
