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
        if (← get).checking then declaredBlock (reader n) sc ss else blockStep (reader n) sc ss }

/-- The levels of the pass. -/
def readerFuel : Nat := 20000

/-- The declaration of the trait `tr` as a program without compile-time code
holds it: its methods whose signatures hold such code are left out
(`openMethods`). -/
def plainTrait (p : Program) (tr : StructDecl) : StructDecl :=
  let open_ := (openMethods p tr).map (·.2.1)
  let methods := ((tr.methods.zipIdx.filter fun (_, k) => !open_.contains k).map (·.1)).map fun fd =>
    { fd with body := if tr.requires fd then fd.body else stubBody }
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
    { structs := (source.structs.filter (·.trait)).map (plainTrait source), funs := [], mark := source.mark
      modules := source.modules, imported := source.imported, cases := source.cases } }
  requestPlain r "main"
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
      { q with structs := q.structs ++ [{ sd with methods }], signatures := new ++ q.signatures }

/-- The program `p` where the conformances of each struct and trait name traits:
a constant of the file that combines some stands for these. -/
def withNamedTraits (p : Program) : Program :=
  { p with structs := p.structs.map fun sd =>
      let sd := { sd with conformances := sd.conformances.flatMap fun k => (traitsIn p 100 (.place (.var k))).getD [k] }
      { sd with copying := inheritedCopying sd [sd] } }

/-- Whether the program declares a constant, a parameter in brackets that
is no plain type parameter bounded by traits, an argument of the type
`Some[K]`, a method with type parameters, a default value that must be
computed, a trait with an initializer, with a default method, whose body is
checked for any type that has the trait, or with a method of a type such as
`List[Self]`, or a declaration or a type parameter two of whose traits have a
method of one name. -/
def usesComptime (p : Program) : Bool :=
  -- A question about the build has an answer at compile time (#1947).
  if p.imported.any (buildFunctions ++ machineFunctions).contains then true else
  let twice (sd : StructDecl) := !((conformedTraits p sd).flatMap fun tr => (tr.methods.map (·.name)).eraseDups).Nodup
  let isTrait (k : Name) := preludeTraits.contains k || p.structs.any fun sd => sd.trait && sd.name == k
  !p.constants.isEmpty || takesSome p || !p.signatures.isEmpty || p.defaults.any (computedDefault p) ||
    p.structs.any twice ||
    (p.structs.any fun sd => sd.trait && sd.methods.any fun fd =>
      fd.name == "__init__" || !sd.requires fd || !plainSignature fd) ||
    p.generics.any fun (key, tps) =>
      key.contains '.' || tps.any fun (_, bs) => bs.isEmpty || !bs.all isTrait ||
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
