import MojoGrimoireProofs.Check.ListMethods
import MojoGrimoireProofs.Soundness.ListMethodRun
import MojoGrimoireProofs.Soundness.ListIndexCheck
import MojoGrimoireProofs.Soundness.ScalarCheckOperand
import MojoGrimoireProofs.Soundness.ScalarCheck
import MojoGrimoireProofs.Soundness.ScalarTyping
import MojoGrimoireProofs.Soundness.ScalarArgCheck
import MojoGrimoireProofs.Check.ElementRead
import MojoGrimoireProofs.Soundness.ScalarPrintCheck
import MojoGrimoireProofs.Soundness.ScalarCheckState
import MojoGrimoireProofs.Soundness.ScalarAssignCheck
import MojoGrimoireProofs.Soundness.ListDeclCheck
import MojoGrimoireProofs.Soundness.ScalarLocals
import MojoGrimoireProofs.Soundness.ListElementWriteCheck
import MojoGrimoire.Core.Source
import MojoGrimoireProofs.Soundness.ScalarControlEffect
import MojoGrimoireProofs.Soundness.ScalarJoin
import MojoGrimoire.Check.State
import MojoGrimoire.Core.Equality
import MojoGrimoireProofs.Soundness.ScalarCallCheck
import MojoGrimoireProofs.Soundness.ScalarReturnCheck
import MojoGrimoireProofs.Soundness.RefDeclCheck
import MojoGrimoireProofs.Soundness.RefWrite
import MojoGrimoireProofs.Soundness.ScalarDiscardDecl

/-!
Checking and running a source block of the fragment of list locals
proceed statement by statement. Each nested scope removes its own
declarations, of scalars, lists and references, and retains assignments to the
enclosing cells. The induction follows the source syntax, including
both branches, the body that may run repeatedly in a while loop,
calls to the functions of a program of the fragment, and `return`.
Code after a `return` is unreachable: the checker checks only its names
and types there, and the interpreter never runs it.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check
open ScalarStmtCheck ScalarCheck

mutual
/-- A statement of the fragment holds no `break` or `continue`. -/
theorem opStmt_ownExits {prog : Program} {L R : List Name} {P : List (Name × Ty)} :
    (s : Stmt) → opStmt prog L R P s = true → Stmt.ownExits s = false
  | .ifElse _ yes no, h => by
    simp only [opStmt, Bool.and_eq_true] at h
    simp [Stmt.ownExits, opBlock_ownExits yes h.1.2, opBlock_ownExits no h.2]
  | .loopExit _, h => by simp [opStmt] at h
  | .pass, _ | .expr _, _ | .ret _, _ | .decl .., _ | .assign .., _ | .print _, _
  | .whileLoop .., _ | .refDecl .., _ | .discard _, _ | .drop _, _ | .dropIfPresent _, _ => rfl

/-- A block of the fragment holds no `break` or `continue`. -/
theorem opBlock_ownExits {prog : Program} {L R : List Name} {P : List (Name × Ty)} :
    (b : List Stmt) → opBlock prog L R P b = true → blockOwnExits b = false
  | [], _ => rfl
  | s :: rest, h => by
    obtain ⟨hs, hr⟩ := Bool.and_eq_true_iff.mp h
    simp [blockOwnExits, opStmt_ownExits s hs, opBlock_ownExits rest hr]
end

end MojoGrimoire.Soundness
