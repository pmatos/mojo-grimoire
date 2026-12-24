import MojoGrimoireProofs.Check.ElaborationTypes
import MojoGrimoireProofs.Check.ElaborationFoldedBodies

/-!
Whole-program acceptance depends only on the verdicts at the bodies selected
by the original program. Instantiation already uses their single lowering.
A program passes when its type and flow checks accept every body.
-/

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab
namespace MojoGrimoire.Check.ValidationPreservation

def BodyPasses (prog : Program) (strict : Bool) : Prop :=
  ∃ missing, checkTypes prog strict = .ok missing ∧ checkFlow prog strict missing = .ok ()

end MojoGrimoire.Check.ValidationPreservation
