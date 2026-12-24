import MojoGrimoire.Core.HelperNames
import MojoGrimoire.Comptime.Declared
import MojoGrimoire.Comptime.Made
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
    { expr := fun sc e => caught (do madeLast (reader n) sc e (← exprStep (reader n) sc e)) fun e => return .call (← marked e) []
      place := fun sc p => placeStep (reader n) sc p
      ty := fun sc t => caught (tyStep (reader n) sc t) fun e => return .struct (← marked e)
      meaning := fun sc t e => meaningStep (reader n) sc t e
      known := fun sc p => knownStep (reader n) sc p
      block := fun sc ss => do
        if (← get).checking then do declaredBlock (reader n) sc (← withRepeats (← blockNames sc) ss) else blockStep (reader n) sc ss }

/-- The levels of the pass. -/
def readerFuel : Nat := 20000

/-- The declaration of the trait `tr` as a program without compile-time code
holds it: its methods that take or give a type of such code are left out. -/
def plainTrait (tr : StructDecl) : StructDecl :=
  let plainTy : Ty → Bool
    | .struct s => (nameParts s).isNone
    | _ => true
  let methods := (tr.methods.filter fun fd => plainTy fd.result && fd.params.all (plainTy ·.ty)).map fun fd =>
    { fd with body := if tr.required.contains fd.name then fd.body else stubBody }
  { tr with methods, required := tr.required.filter fun m => methods.any (·.name == m) }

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

/-- The program that runs, from the functions that `main` reaches and those
that the program exports. -/
def reached (r : Reader) : M Program := do
  let source := (← get).source
  modify fun st => { st with out :=
    { structs := (source.structs.filter (·.trait)).map plainTrait, funs := [], mark := source.mark
      modules := source.modules, imported := source.imported, cases := source.cases } }
  requestPlain r "main"
  modify fun st => { st with out := { st.out with markers := traitMethodMarkers source } }
  drain r 1000000
  for (w, _) in exports source do requestExported r w
  drain r 1000000
  pure (← get).out

/-- The program `source` with each struct given the methods that it takes from
its traits. -/
def withDefaults (source : Program) : Program :=
  { withInherited source with structs := source.structs.map fun sd =>
      if sd.trait then sd else StructDecl.withTraitMethods source sd }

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

/-- Whether `key` names a static method, `S.m`, of a struct of the program. -/
def isStaticMethod (p : Program) (key : Name) : Bool :=
  match key.splitOn "." with
  | [s, m] => p.structs.any fun sd => sd.name == s && sd.statics.contains m
  | _ => false

/-- The traits of the library that a loop asks for, each with the constant and the
method that it requires of a struct (#2047). -/
def iterationTraits : List (Name × Name × Name) :=
  [("Iterable", "IteratorType", "__iter__"), ("IterableOwned", "IteratorOwnedType", "__iter__"),
   ("Iterator", "Element", "__next__")]

/-- Whether a call of the program gives a method its type parameters in brackets,
as in `a.m[T](x)`, or in `a[T](x)`, which calls `__call__` (#2047): some method
has type parameters, and the program has a call of something at an index that is
no function. -/
def givesMethodTypes (p : Program) : Bool :=
  let mark : Expr → Expr
    | .callValue t (.place (.index (.var f) i)) args =>
      if (findFun p f).isSome then .callValue t (.place (.index (.var f) i)) args else .int 0
    | .callValue _ (.place (.index ..)) _ => .int 0
    | e => e
  let marked (fd : FunDecl) : Bool := FunDecl.mapIn id mark fd != fd
  p.generics.any (·.1.contains '.') &&
    (p.funs.any marked || p.structs.any fun sd => (sd.methods ++ sd.init.toList ++ sd.replacedInits).any marked)

/-- Whether the signature `sig`, kept under `key`, has only the type parameters
of a method that repeats a name whose calls the model does not resolve
(`resolvedName`), such as an operator. -/
def unresolvedRepeat (key : Name) (sig : CtSig) : Bool :=
  match key.splitOn "." with
  | [s, m] => m.contains '#' && !resolvedName (some s) ((m.splitOn "#").headD m) &&
      (plainTypeParams? sig.params).isSome && sig.claims.isEmpty
  | _ => false

/-- Whether the program declares a constant, a parameter in brackets that
is no plain type parameter bounded by traits, a type with cases and
parameters, an argument whose type leaves parameters open, a static method with type parameters, whose calls name no
receiver that says which struct's it is, a function or a method with type
parameters among several of its name whose calls the model resolves
(`resolvedName`), or a default value that must be computed, gives type
parameters to a method (`givesMethodTypes`), or declares a struct that conforms
to one of `iterationTraits`. -/
def usesComptime (p : Program) : Bool :=
  -- The text of a helper of the library has parameters in brackets (#2053).
  if p.imported.any helperNames.contains then true else
  -- A question about the build has an answer at compile time (#1947).
  if p.imported.any (buildFunctions ++ machineFunctions ++ smallNames.map (·.1)).contains then true else
  if p.structs.any isLibraryDType then true else
  if p.cases.any fun t => (signature? p t.name).isSome then true else
  let isTrait (k : Name) := preludeTraits.contains k || p.structs.any fun sd => sd.trait && sd.name == k
  !p.constants.isEmpty || p.structs.any (·.conformances.any fun k => iterationTraits.any (·.1 == k)) || takesOpen p ||
    givesMethodTypes p || p.signatures.any (fun (key, sig) => !unresolvedRepeat key sig) ||
    p.defaults.any (computedDefault p) || p.generics.any fun (key, tps) =>
    isStaticMethod p key || tps.any (fun (_, bs) => bs.isEmpty || !bs.all isTrait) || p.funs.countP (·.name == key) > 1 ||
      p.structs.any fun sd => sd.methods.countP (fun fd => sd.name ++ "." ++ fd.name == key && resolvedName (some sd.name) fd.name) > 1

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
