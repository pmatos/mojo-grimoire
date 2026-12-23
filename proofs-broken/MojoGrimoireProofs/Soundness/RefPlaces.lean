import MojoGrimoireProofs.Soundness.ReadOnly
import MojoGrimoireProofs.Check.RefFacts

/-!
The references that a run makes, seen from the places of the program. A
place locates the reference of its variable, followed by a step for each
of its fields, and for each index a step to an element or none: the one
element of an `Int` is the `Int` itself. `At` says this, up to the values
of the indices and to which indices take a step, which depends on the
values in the store. It holds of every reference that locating a place
gives, at any fuel and from any machine, whatever its indices run.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp MojoGrimoire.Check.RefFacts

/-- Every reference that locating a place gives lies at the place. -/
theorem placeRef_at {prog : Program} {env : Env} : ∀ (fuel : Nat) (p : Place) {m m' : Machine} {r : Ref},
    (placeRef prog fuel env p).run m = (.ok r, m') → At env p r
  | 0, _, _, _, _, ok => by simp only [placeRef] at ok; cases ok
  | n + 1, p, m, m', r, ok => by
    simp only [placeRef] at ok
    obtain ⟨s, s', ok⟩ := runNested_ok ok
    cases p with
    | var x =>
      cases found : env.lookup x with
      | none => simp only [lookupVar, found] at ok; cases ok
      | some b => simp only [lookupVar, found] at ok; cases ok; exact .var found
    | field q f =>
      obtain ⟨base, t, inner, last⟩ := runBind_ok ok
      cases last
      exact .field f (placeRef_at n q inner)
    | transferred q => exact .transferred (placeRef_at n q ok)
    | index q i =>
      obtain ⟨base, t, inner, rest⟩ := runBind_ok ok
      have here := placeRef_at n q inner
      obtain ⟨v, t1, _, rest⟩ := runBind_ok rest
      obtain ⟨k, t2, _, rest⟩ := runBind_ok rest
      obtain ⟨w, t3, _, rest⟩ := runBind_ok rest
      cases w with
      | list es =>
        obtain ⟨j, t4, _, last⟩ := runBind_ok rest
        cases last
        exact .elem i j here
      | int z =>
        obtain ⟨_, t4, _, last⟩ := runBind_ok rest
        cases last
        exact .int i here
      | _ => cases rest

end MojoGrimoire.Soundness
