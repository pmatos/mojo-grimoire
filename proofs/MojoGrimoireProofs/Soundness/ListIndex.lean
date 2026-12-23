import MojoGrimoireProofs.Soundness.ScalarCallValue
import MojoGrimoireProofs.Soundness.StructEval
import MojoGrimoireProofs.Soundness.ScalarStore

/-!
Locating an element `xs[i]` of a list variable that is no reference. The run locates the
variable, evaluates the index, and only then reads the list in the
variable's cell and compares the index with its length. An index out of
bounds ends the run with an error that soundness permits. The index may
call functions, which overwrite only scalars, so the list is still the one
that the variable held before. So the element is a scalar operand, which a
later operand leaves at its type (`elemRuns`).
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- The position that an index names in a list of length `n` is below `n`.
Checking it changes nothing, and may stop at an index out of bounds. -/
theorem positionRuns (n : Nat) (k : Int) (m : Machine) :
    Executes (position n k) m (fun j store => j < n ∧ store = m.store) := by
  unfold position
  split
  · rename_i inside
    simp only [Bool.and_eq_true, decide_eq_true_eq] at inside
    exact Executes.pure ⟨by omega, rfl⟩
  · exact Executes.outOfBounds _ _

end MojoGrimoire.Soundness
