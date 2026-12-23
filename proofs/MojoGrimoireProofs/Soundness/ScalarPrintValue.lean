import MojoGrimoireProofs.Soundness.ScalarCallValue

/-!
Evaluating `print` used as a value, in a program of the fragment: it writes
the line of its arguments and gives `None`, its arguments evaluated in order,
and their calls overwrite only scalars in cells of the caller's variables.
-/

namespace MojoGrimoire.Soundness

variable {building : Bool}
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- Writing a line of `print` changes no cell of the store. -/
theorem emitRuns (line : String) (m : Machine) :
    RunsAs (emit line) m (fun _ s => s.store = m.store) := by
  intro depth
  exact ⟨rfl, rfl⟩

end MojoGrimoire.Soundness
