import MojoGrimoireProofs.Check.ElementRead
import MojoGrimoireProofs.Soundness.ScalarArgCheck

/-!
Checking a read of an element `xs[i]` of a list variable, in the type and
flow phases with not every check on. The index is checked as an argument
of type `Int`, and the list must be initialized where the checker
validates ownership. A negative constant index is
rejected only once the functions are instantiated, so a proof about the
type and flow phases does not use it: an index out of bounds, negative or
not, ends a run with an error that soundness permits. The facts here take
what checking the index gives, whatever the expressions of the fragment.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

/-- A check that leaves the state as it was changes nothing but the
changes recorded: it reads the state. -/
theorem CheckReads.ofReadOnly {α : Type} {x : CheckM α} (h : CallInput.ReadOnly x) (s : Check.State) :
    CheckReads x s (fun _ => True) := by
  intro c a s' ok
  obtain rfl := h _ _ _ ok
  exact ⟨rfl, trivial⟩

end MojoGrimoire.Soundness
