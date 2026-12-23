import MojoGrimoireProofs.Check.ElaborationDropFails
import MojoGrimoireProofs.Check.PlaceCases

/-!
The statement of the second-pass induction of #38 (`DropBelow`), the
analogue of `SwapPreservation.SwapBelow`: each function of the expression
checker's mutual block, given a wrapping (`Wraps`) of its argument whose
measure is below `n`, tracks (`Tracks`) its source check from any start
of the same shape that is quiet, outside instantiation and can destroy
every place that the wrapping releases (`Start`). A function that gives
the places an argument is read from gives them up to the releases in their
indices (`Located`), with the same marks. The module also holds the
lookup and the form type of a place that the steps use, and the step for
typing a place.
-/

namespace MojoGrimoire.Check.TypeCleanup

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup CallInput
  StoragePreservation

/-- The places an argument is read from, and the mark after it, with the
releases in their indices erased. -/
def located (r : List Place × Nat) : List Place × Nat := (r.1.map stripPlace,r.2)

/-- The places and marks of the arguments of a call that `checkArgs` gives,
up to the releases in the indices of the places. -/
def Located (a b : List (List Place × Nat)) : Prop := a.map located = b.map located

/-- Proves that a call made by a function of the mutual block has a smaller
measure than the call it is made in. -/
macro "drop_bound" : tactic => `(tactic| (first | (simp <;> omega) | (simp at * <;> omega)))

end MojoGrimoire.Check.TypeCleanup
