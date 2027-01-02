import MojoGrimoire.Comptime.BoundedType
import MojoGrimoire.Comptime.Request

/-!
What the claims that hold somewhere give the types there: the traits of a type
parameter, and those that a struct has under a condition (#1945).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The archetype `sd` of the program `out` with the bound `k` too. The methods that it
has keep their places. -/
def withBound (out : Program) (sd : StructDecl) (k : Name) : StructDecl :=
  let wide := boundedType out "" "" (sd.conformances ++ [k])
  let own (fd : FunDecl) : FunDecl := Parse.FunDecl.renameStruct wide.name sd.name fd
  let shape (m : FunDecl × Bool) := (m.1.name, m.2, m.1.params.map (·.ty))
  let more := (wide.withStatics.map fun (fd, static) => (own fd, static)).filter fun m =>
    !sd.withStatics.any (shape · == shape m)
  { wide with
    name := sd.name, methods := sd.methods ++ more.map (·.1), statics := staticNames (sd.withStatics ++ more)
    replacedInits := wide.replacedInits.map own, init := wide.init.map own }

/-- Lets the struct or the archetype `a` be used as one with the trait
`k` too, which a claim gives it. -/
def widen (r : Reader) (a k : Name) : M Unit := do
  let st ← get
  if st.widened.contains (a, k) then return
  let i := st.out.structs.findIdx (·.name == a)
  let some sd := st.out.structs[i]? | return
  let st := { st with
    widened := (a, k) :: st.widened
    before := if (st.before.lookup a).isSome then st.before else (a, sd) :: st.before }
  if !sd.archetype then
    let marked := match st.out.markers.lookup a with
      | none => (a, { claimed := true }) :: st.out.markers
      | some _ => st.out.markers.map fun (key, m) => (key, if key == a then { m with claimed := true } else m)
    set { st with out := { st.out with structs := st.out.structs.set i (withTraits sd [k]), markers := marked } }
    for tr in traitAndParents st.source k do
      for fd in ((← sourceStruct? tr).elim [] (·.methods)) do callMethod r (some a) fd.name
    return
  let wide := withBound st.out sd k
  let markers := (boundMarkers st.out wide).filter fun (key, _) => (st.out.markers.lookup key).isNone
  set { st with out := { st.out with
    markers := st.out.markers ++ markers, structs := st.out.structs.set i wide } }
  writeBounds wide

/-- Gives each type what the claims `facts`, which hold somewhere, give it. -/
def grantHeld (r : Reader) (facts : List Claim) : M Unit := do
  if facts.isEmpty then return
  let st ← get
  for (a, k, claim, _) in st.conforms do
    if !st.widened.contains (a, k) then
      let holds := if isArchetype st.out a then facts.contains claim else proved? facts claim == some true
      if holds then widen r a k
  for (x, m, claim) in st.waiting do
    if proved? facts claim == some true then callMethod r (some x) m

/-- The scope `sc` where the claims `cs` are known too. -/
def withFacts (r : Reader) (sc : Scope) (cs : List Claim) : M Scope := do
  let facts := (withParents (← get) (sc.facts ++ cs)).eraseDups
  grantHeld r facts
  pure { sc with facts, before := sc.before ++ [(sc.names.length, sc.facts)] }

/-- The claims that are known in `sc` where the variable `x` is declared, if it is one of its names. -/
def Scope.factsOf? (sc : Scope) (x : Name) : Option (List Claim) :=
  (sc.names.findIdx? (·.1 == x)).map fun i =>
    ((sc.before.find? fun (n, _) => sc.names.length - i ≤ n).map (·.2)).getD sc.facts

/-- The struct `s` of the program with the parameters `params`, by its name
there (`requestStruct`), with what the claims that hold in `sc` give it. -/
def reachStruct (r : Reader) (sc : Scope) (s : Name) (params : List (Name × Meaning)) : M Name := do
  let x ← requestStruct r s params
  grantHeld r sc.facts
  pure x

/-- Whether the claims of the scope `sc` contradict each other, as in a branch whose condition is
false. Everything that has a condition holds there. -/
def Scope.neverHolds (sc : Scope) : Bool := !sc.facts.isEmpty && proved? sc.facts (.truth false) == some true

/-- Whether the type `t` is one of the library with a condition for the trait `k`, which it
does not meet: `List[M]` where `M` lacks `k`. -/
def unmetByLibrary (st : State) (t : Ty) (k : Name) : Bool :=
  !(t matches .unknown) && ((Ty.structNames t).all fun s => t != .struct s || (findStruct st.out s).isNone) &&
    !(Ty.structNames t).isEmpty && !meetsBound st.out t k st.withLibrary

end MojoGrimoire.Comptime
