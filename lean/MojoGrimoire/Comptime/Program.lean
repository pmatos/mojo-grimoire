import MojoGrimoire.Comptime.Declared
import MojoGrimoire.Comptime.Made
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

/-- The function `fd` with the signature `sig`, where the types of its
arguments name the struct `b` with no brackets: the parameters of `b` are
parameters of `fd` then, which only its arguments give. So is the type of an
argument declared `Some[K]`. `k` tells apart those of each argument. -/
def openedParams (p : Program) (fd : FunDecl) (sig : CtSig) : FunDecl × CtSig :=
  let step := fun ((ps, qs) : List Param × List CtParam) ((a, k) : Param × Nat) =>
    match a.ty with
    | .struct s =>
      if let some bounds := someBounds? s then
        (ps ++ [{ a with ty := .struct s!"_{k}_Some" }], qs ++ [{ kind := .inferred, name := s!"_{k}_Some", bounds }]) else
      match p.structs.any (·.name == s), (signature? p s).filter (!·.params.isEmpty) with
      | true, some own =>
        let name (x : Name) := s!"_{k}_{x}"
        let new := own.params.map fun q => { q with name := name q.name, kind := CtKind.inferred, default := none }
        let args := own.params.map fun q => (if q.kind == .keyword then q.name ++ "=" else "") ++ name q.name
        (ps ++ [{ a with ty := .struct (instanceName s args) }], qs ++ new)
      | _, _ => (ps ++ [a], qs)
    | _ => (ps ++ [a], qs)
  let (ps, qs) := fd.params.zipIdx.foldl step ([], [])
  ({ fd with params := ps }, { sig with params := qs ++ sig.params })

/-- The declarations `fds` of the struct `owner`, or of the file, with the
parameters that `openedParams` finds, and the new signatures. The receiver of
a method is of its own struct. -/
def openedDecls (p : Program) (owner : Option Name) (fds : List FunDecl) :
    List FunDecl × List (Name × CtSig) :=
  let step (acc : List FunDecl × List (Name × CtSig)) (fd : FunDecl) : List FunDecl × List (Name × CtSig) :=
    let key := signatureKey owner fd.name (acc.1.countP fun (g : FunDecl) => g.name == fd.name)
    let (self, others) := fd.params.partition fun (a : Param) => a.name == "self"
    let sig := (signature? p key).getD {}
    let (fd', sig') := openedParams p { fd with params := others } sig
    if sig' == sig then (acc.1 ++ [fd], acc.2)
    else (acc.1 ++ [{ fd' with params := self ++ fd'.params }], acc.2 ++ [(key, sig')])
  fds.foldl step ([], [])

/-- Whether a function or a method of the program has an argument declared
`Some[K]`. -/
def takesSome (p : Program) : Bool :=
  let takes (fd : FunDecl) : Bool := fd.params.any fun a => match a.ty with
    | .struct s => (someBounds? s).isSome
    | _ => false
  p.funs.any takes || p.structs.any fun sd => (sd.methods ++ sd.init.toList ++ sd.replacedInits).any takes

/-- The program with the parameters that `openedDecls` finds. -/
def withOpened (p : Program) : Program :=
  if !takesSome p && p.structs.all fun (sd : StructDecl) => (signature? p sd.name).isNone then p else
  let (funs, new) := openedDecls p none p.funs
  p.structs.foldl (init := { p with funs, structs := [], signatures := new ++ p.signatures })
    fun (q : Program) (sd : StructDecl) =>
      let (methods, new) := openedDecls p (some sd.name) sd.methods
      let (inits, more) := openedDecls p (some sd.name) (writtenInits sd)
      { q with structs := q.structs ++ [withWrittenInits { sd with methods } inits]
               signatures := more ++ new ++ q.signatures }

/-- The program `source` with each struct given the methods that it takes from
its traits. -/
def withDefaults (source : Program) : Program :=
  { withInherited source with structs := source.structs.map fun sd =>
      if sd.trait then sd else StructDecl.withTraitMethods source sd }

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
is no plain type parameter bounded by traits, an argument of the type
`Some[K]`, a static method with type parameters, whose calls name no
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
  let isTrait (k : Name) := preludeTraits.contains k || p.structs.any fun sd => sd.trait && sd.name == k
  !p.constants.isEmpty || p.structs.any (·.conformances.any fun k => iterationTraits.any (·.1 == k)) || takesSome p || givesMethodTypes p || p.signatures.any (fun (key, sig) => !unresolvedRepeat key sig) ||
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
