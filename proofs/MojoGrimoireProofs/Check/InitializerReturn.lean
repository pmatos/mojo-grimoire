import MojoGrimoireProofs.Check.InitializerAssign
import MojoGrimoire.Check.Block

/-!
A value return in an initializer assigns to the whole receiver before
leaving the body. The end test concerns the old receiver, so retain
its record through the value check and the recording of the write.
-/

namespace MojoGrimoire.Check
open MojoGrimoire.Core TypeCleanup CallInput

theorem copyVar_mode (prog : Program) (x : Name) :
    checkExprAs prog false (.copy (.var x)) false (some (.var "self")) =
      checkExpr prog (.copy (.var x)) := by
  rw [checkExpr_asValue, checkExprAs, checkExprAs]

end MojoGrimoire.Check
