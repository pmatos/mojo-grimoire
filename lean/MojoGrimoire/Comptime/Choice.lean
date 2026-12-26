import MojoGrimoire.Comptime.TraitDefaults

/-!
Which of several declarations of one name a call runs, when some of them have
parameters in brackets (#1917).

A call may run each declaration whose parameters in brackets it gives or tells.
Such a declaration competes as the one without them that it stands for, by the
rule for all overloads (`MojoGrimoire.Check.Score`): a parameter whose type may
be any type takes its argument in memory, and among declarations that fit
equally well the one with the fewest parameters in brackets wins
(`tests/sweep/variadic-overloads/README.md`).

A body with type parameters is read once for all types, so its calls choose
there: `f(x)` runs the same declaration in every copy of the body, whatever type
`x` has in it.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- A declaration that a call may run: its place among those of its name, its
name in `Program.defaults`, its parameters but the receiver, and its signature
in brackets. `skipped` counts the parameters before these, which are the value
that an initializer makes. `implicit` says that it is an initializer declared
`@implicit`. -/
structure Rival where
  index : Nat
  key : Name
  params : List Param
  sig : CtSig
  skipped : Nat := 0
  implicit : Bool := false

/-- Those of the rivals `cs` that the call of the method `m` of `receiver` runs. A call
through a trait takes the default of the trait beside a method that does not stand
for it (`Markers.supplied`). -/
def throughTrait {α : Type} (st : State) (receiver : Option Expr) (m : Name) (cs : List (Rival × α)) : List (Rival × α) :=
  let supplied := cs.filter fun (c, _) => ((st.source.markers.lookup c.key).map (·.supplied)).getD false
  match receiver with
  | some (.place p) =>
    if st.checking || supplied.isEmpty || (st.viaTrait.lookup s!"{st.current} {Print.placeText p}.{m}").isNone then cs else supplied
  | _ => cs

/-- The name under which the rivals of a call stand in the program where it
chooses among them. -/
def rivalName : Name := "rival__of"

/-- What the call of a rival whose parameters in brackets are `bound` sees of the
number and the use of these. -/
def Rival.markers (st : State) (c : Rival) (bound : List (Name × Meaning)) : Markers :=
  let any (p : Param) : Bool := match p.ty with
    | .struct x => match c.sig.params.find? (·.name == x), bound.lookup x with
      | some q, some (.type _) => !(boundNames st.source (st.source.structs.length + 1) q.bounds).contains "TrivialRegisterPassable"
      | _, _ => false
    | _ => false
  let m := (st.source.markers.lookup c.key).getD {}
  let size := c.params.findSome? fun p => match packTyName? p.ty with
    | some t => match bound.lookup (paramName t) with
      | some (.types _ ts _) => some ts.length
      | _ => some 0
    | none => none
  let m := size.elim m (slotMarkers c.params · m)
  { m with
    slash := m.slash.map (· - c.skipped)
    star := m.star.map (· - c.skipped)
    brackets := (c.sig.params.map fun q => if q.kind == .variadic then 2 else 1).sum + c.params.countP (opensDefault c.sig.params ·.ty)
    generic := (c.params.filter any).map (·.name)
    literals := (c.params.filter fun p => (literalParam? p.ty).isSome).map (·.name)
    implicit := c.implicit }

/-- The arguments of a call that tell what its parameters in brackets are, with the types of their
parameters: a member `.c` of the type expected tells nothing (#1819). -/
def telling (args : List (Ty × Expr)) : List (Ty × Expr) := args.filter (!startsExpected ·.2)

/-- The call of `f`, which stands for the error that none or more than one of its declarations
fits. That comes before the lack of a type for a member `.c` among the arguments. -/
def misfitCall (f : Name) (args : List Expr) : Expr :=
  .call f (args.map fun e => if startsExpected e then .int 0 else e)

/-- The rival that the call with the arguments `args` runs, or the callee that
stands for the error of none or of more than one. `bind` gives a rival's
parameters in brackets. When an argument has an error of its own, that is
reported instead. -/
def chooseRival (r : Reader) (sc : Scope) (f : Name) (cs : List Rival) (outer : List (Name × Meaning))
    (args : List Expr) (bind : Rival → M (List (Name × Meaning))) : M (Except Name Rival) := do
  let start ← get
  let mut declared : List (FunDecl × Markers × List (Name × Expr)) := []
  for c in cs do
    let one : M (FunDecl × List (Name × Meaning)) := do
      let bound ← bind c
      let fd ← stub r (bound ++ outer) { sc.within with
        name := overloadName rivalName (c.index + 2), params := c.params, result := .int, raises := false, origin := none }
      pure (fd, bound)
    match one.run (← get) with
    | .ok ((fd, bound), st) =>
      set st
      declared := declared ++ [(fd, c.markers st bound, (st.source.defaults.lookup c.key).getD [])]
    | .error (.rejected _) => pure ()
    | .error e => throw e
  -- One more, which no call fits, so that there are always several.
  let never : FunDecl := { sc.within with
    name := overloadName rivalName 1, params := (List.range (args.length + 1)).map fun i => ⟨.read, s!"${i}", .int⟩
    result := .int, raises := false, origin := none, body := stubBody }
  let out := (← get).out
  set start
  let prog := { out with
    funs := out.funs ++ declared.map (·.1) ++ [never]
    markers := out.markers ++ declared.map fun (fd, m, _) => (fd.name, m)
    defaults := out.defaults ++ declared.map fun (fd, _, ds) => (fd.name, ds.map fun (x, _) => (x, .int 0)) }
  let typed ← typeWhere prog sc.within sc.wrap .int (.call rivalName args)
  -- The next expression stands among the declarations as they were.
  modify fun st => { st with ready := start.ready }
  let callee := match typed with
    | some (_, .call g _) => calleeName g
    | _ => rivalName
  if isAmbiguousName callee then return .error (ambiguousName f)
  let chosen := cs.find? fun c => callee.takeWhile (· != '*') == overloadName rivalName (c.index + 2)
  pure (chosen.elim (.error (noMatchName f)) .ok)

/-- The declaration of the name `f` among `cs` that the call with the text `call`
runs (`chooseRival`). The pass that checks every declaration keeps the choice
for the copies of the body. -/
def chosenRival (r : Reader) (sc : Scope) (f call : Name) (cs : List Rival) (outer : List (Name × Meaning))
    (args : List Expr) (bind : Rival → M (List (Name × Meaning))) : M (Except Name Rival) := do
  let st ← get
  let key := s!"{st.current} {call}"
  if !st.checking then
    if let [i] := (st.chosen.filterMap fun (k, i) => if k == key then some i else none).eraseDups then
      if let some c := cs.find? (·.index == i) then return .ok c
  let c ← chooseRival r sc f cs outer args bind
  if st.checking then
    if let .ok c := c then modify fun st => { st with chosen := (key, c.index) :: st.chosen }
  pure c

/-- A function or a method as written, with what its parameters in brackets
are in the program that is checked, and its name there. -/
structure Own where
  source : FunDecl
  key : Name
  name : Name
  sig : CtSig := {}
  params : List (Name × Meaning) := []

/-- The functions `fds` of the struct `owner`, or of the file, with their
signatures in brackets. One of several of a name that has such a signature
gets a name of its own. -/
def ownSignatures (source : Program) (owner : Option Name) (fds : List FunDecl) : List Own :=
  fds.zipIdx.map fun (fd, i) =>
    let key := signatureKey owner fd.name ((fds.take i).countP (·.name == fd.name))
    let sig := (signature? source key).getD {}
    let many := fds.countP (·.name == fd.name) > 1
    { source := fd, key, sig, name := if many && sig != {} then s!"{fd.name}__of{i}" else fd.name }

/-- The name of the declaration in `Program.markers` and `Program.defaults`. -/
def Own.markerKey (o : Own) : Name := o.key.replace "#" "$"

/-- The declaration of the struct `owner`, or of the file, with a name for each
parameter in brackets that tells only its place: `$0`, `$1`, and so on. -/
def Own.unnamed (source : Program) (owner : Option Name) (o : Own) : Declared :=
  let places := o.sig.params.zipIdx.map fun (p, i) => (p.name, Ty.struct s!"${i}")
  let ty := Ty.substStructs places
  { owner, line := 0, raises := o.source.raises, markers := (source.markers.lookup o.markerKey).getD {}
    decl := { o.source with result := ty o.source.result, params := o.source.params.map fun p => { p with ty := ty p.ty } } }

/-- Whether the declaration of the struct `owner`, or of the file, repeats one of
`earlier`: one has parameters in brackets, these are of the same kinds with the
same types or bounds, whatever their names and default values, and nothing else
tells the two apart (`Declared.distinct`). -/
def Own.repeats (source : Program) (owner : Option Name) (o : Own) (earlier : List Own) : Bool :=
  let brackets (o : Own) := (o.sig.params.map fun p => (p.kind, p.ty, p.bounds.mergeSort (· ≤ ·)),
    o.source.params.map (opensDefault o.sig.params ·.ty))
  o.sig != {} && earlier.any fun q => q.source.name == o.source.name && brackets q == brackets o && q.sig.claims == o.sig.claims &&
    !(o.unnamed source owner).distinct source (q.unnamed source owner)

end MojoGrimoire.Comptime
