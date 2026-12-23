import MojoGrimoireProofs.Soundness.Execution
import MojoGrimoire.Soundness.Statement
import MojoGrimoireProofs.Soundness.ScalarLocals
import MojoGrimoireProofs.Soundness.ScalarWeaker
import MojoGrimoireProofs.Soundness.ScalarCleanup

/-!
The shared exit of an ordinary function. Falling through cleans up
owned locals, leaving all borrows intact. Cleanup never writes a
struct, even when the block may have written through a mutable path.
An explicit return has already dealt with its locals.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- If no struct changed, every list of allowed paths suffices. -/
theorem Confined.allow {env result old new} (h : Confined env result old new) (fields : List Ref) :
    ConfinedTo fields env result old new := by
  refine ⟨h.size, h.outside, fun slot => ?_, h.fresh⟩
  exact .same slot ((h.structs slot).unchanged (by simp))

end MojoGrimoire.Soundness
