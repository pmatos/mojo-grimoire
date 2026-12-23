import MojoGrimoireProofs.Check.ElaborationTypes
import MojoGrimoireProofs.Check.ElaborationFoldedBodies

/-!
Whole-program acceptance depends only on the verdicts at the bodies selected
by the original program. Instantiation already uses their single lowering.
The two selection equalities connect to the independent proofs for folding
and indexed calls.
-/

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab
namespace MojoGrimoire.Check.ValidationPreservation

def BodyPasses (prog : Program) (strict : Bool) : Prop :=
  ∃ missing, checkTypes prog strict = .ok missing ∧ checkFlow prog strict missing = .ok ()

theorem checks_iff (p : Program) (b : Thunk Program) :
   checkWithBodies p b = .ok () ↔ checkTiers p b false = .ok () ∧
     (programFolds p = true → checkFolded p = .ok ()) := by
  cases a : checkTiers p b false <;> cases f : programFolds p <;>
    cases c : checkFolded p <;>
    simp [checkWithBodies, a, f, c, Bind.bind, Except.bind, Pure.pure, Except.pure]

end MojoGrimoire.Check.ValidationPreservation
