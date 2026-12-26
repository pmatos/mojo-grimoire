import MojoGrimoire.Comptime.Expression
import MojoGrimoire.Comptime.Meaning
import MojoGrimoire.Comptime.Request

/-!
A member of the type that is expected, `.name` (#1819).

`.name` where a value of the struct `S` is expected is the constant `S.name`,
as it is a static method or a case of it. Which struct is expected is known
only once types are inferred, when no constants are left. So the program that
runs keeps the value of each constant that some `.name` may stand for: those of
that name, of each struct (`MojoGrimoire.Parse.TyEnv.memberOfType`). For `.name(…)`
it has the methods of that name.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The structs of the running program that have a constant `c` of their own.
One without parameters in brackets is put there. -/
def structsWith (r : Reader) (c : Name) : M (List Name) := do
  let source := (← get).source
  let owners := (source.constants.filter fun k => declaresName k.name c && k.sig.params.isEmpty).filterMap (·.owner)
  let owners := owners.filter fun s => source.structs.any fun sd => sd.name == s && !sd.trait
  for s in owners do
    if (signature? source s).isNone then let _ ← requestStruct r s []
  pure (((← get).structs.filter (owners.contains ·.2.1)).map (·.1))

/-- Has the methods `m` of each struct that `.m(…)` may call. -/
def callExpected (r : Reader) (m : Name) : M Unit := do
  let source := (← get).source
  for sd in source.structs do
    if !sd.trait && sd.methods.any (·.name == m) && (signature? source sd.name).isNone then
      let _ ← requestStruct r sd.name []
  callMethod r none m

/-- Keeps the values of the constants that `e` may stand for, if it is `.name`.
One whose value is an error, or that is just being computed, is none. -/
def keepExpected (r : Reader) (sc : Scope) (e : Expr) : M Unit := do
  let .call f (.str c :: _) := e | return
  if f == caseOfExpected true then callExpected r c
  unless f == caseOfExpected true || f == caseOfExpected false do return
  for s in ← structsWith r c do
    unless (← get).out.constants.any fun k => k.owner == some s && k.name == c do
      let value : M Unit := do
        let some m@(.value _ t) ← memberMeaning r { sc with static := true } (.type (.struct s)) c | return
        let v ← use r { sc with static := false } c m
        modify fun st => { st with out := { st.out with
          constants := st.out.constants ++ [⟨some s, c, {}, t, some v, 0, []⟩] } }
      match value.run (← get) with
      | .ok (_, st) => set st
      | .error _ => pure ()

end MojoGrimoire.Comptime
