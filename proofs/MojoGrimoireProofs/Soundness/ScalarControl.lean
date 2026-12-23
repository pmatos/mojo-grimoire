import MojoGrimoireProofs.Soundness.ScalarLocals
import MojoGrimoireProofs.Soundness.ScalarWeaker

/-!
Scalar branch and loop execution follows the Boolean value of the
condition, which may call a function and so overwrite the store. Each iteration starts with the loop head's invariant, runs
in its own local scope, and uses the remaining fuel for the next test;
no `break` or `continue` leaves it, so it always goes on to that test
(`Executes.iterate`).
Neither changes a cell that the outer variables do not name, and a
`return` inside either leaves it early.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

variable {prog : Program}

/-- A value of the type `Bool` is a Boolean. -/
theorem ValueOf.bool {v : Value} (typed : ValueOf .bool v) : ∃ b, v = .bool b := by
  rcases typed with ⟨-, h⟩ | typed
  · cases h
  · cases typed with | bool b => exact ⟨b, rfl⟩

end MojoGrimoire.Soundness
