import MojoGrimoire.Comptime.Request

/-!
What the claims that hold somewhere give the types there: the traits of a type
parameter, and those that a struct has under a condition (#1945).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- Lets the struct or the archetype `a` be used as one with the trait
`k` too, which a claim gives it. -/
def widen (r : Reader) (a k : Name) : M Unit := do
  let st ← get
  if st.widened.contains (a, k) then return
  let i := st.out.structs.findIdx (·.name == a)
  let some sd := st.out.structs[i]? | return
  let st := { st with widened := (a, k) :: st.widened }
  if !sd.archetype then
    set { st with out := { st.out with structs := st.out.structs.set i (withTraits sd [k]) } }
    for tr in traitAndParents st.source k do
      for fd in ((← sourceStruct? tr).elim [] (·.methods)) do callMethod r (some a) fd.name
    return
  let bounds := sd.conformances ++ [k]
  let wide := boundedType st.out "" "" bounds
  let own (fd : FunDecl) : FunDecl := Parse.FunDecl.renameStruct wide.name a fd
  -- Those that it has keep their places.
  let more := (wide.methods.map own).filter fun fd =>
    !sd.methods.any fun gd => gd.name == fd.name && gd.params.map (·.ty) == fd.params.map (·.ty)
  let wide := { wide with
    name := a, methods := sd.methods ++ more, statics := (sd.statics ++ wide.statics).eraseDups, replacedInits := wide.replacedInits.map own, init := wide.init.map own }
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
  pure { sc with facts }

/-- The struct `s` of the program with the parameters `params`, by its name
there (`requestStruct`), with what the claims that hold in `sc` give it. -/
def reachStruct (r : Reader) (sc : Scope) (s : Name) (params : List (Name × Meaning)) : M Name := do
  let x ← requestStruct r s params
  grantHeld r sc.facts
  pure x

end MojoGrimoire.Comptime
