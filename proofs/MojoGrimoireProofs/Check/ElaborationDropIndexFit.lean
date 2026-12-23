import MojoGrimoireProofs.Check.ArgCases
import MojoGrimoireProofs.Check.ElaborationDropIndexLists

/-!
The `Int` fit of a place read as an assigned index: the place read is the
same check as a value, requiring the implicit copy of an `Int` checks
nothing, and any other type fails the fit with or without that copy. A unit
check followed by `pure ()` is that check; the release of a place read
destroys nothing before its subscript. These lemmas let `tracks_placeArg`
track the argument check of a place against its value check and fit.
-/

namespace MojoGrimoire.Check.TypeCleanup

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup CallInput
  StoragePreservation

/-- A place read destroys nothing before its subscript. -/
theorem prePlain_place (pre : List Place) (b : Place) : prePlain pre (.place b) = true := by
  unfold prePlain
  cases pre.isEmpty <;> rfl

/-- A unit-valued check followed by `pure ()` is that check. -/
theorem bind_unit_pure (m : CheckM Unit) : (m >>= fun _ => Pure.pure ()) = m := by
  funext st
  change ((m st).bind (fun p => (Pure.pure () : CheckM Unit) p.2)) = m st
  cases hx : m st with
  | error e => rfl
  | ok pair =>
    obtain ⟨u, st'⟩ := pair
    cases u
    rfl

end MojoGrimoire.Check.TypeCleanup
