import MojoGrimoireProofs.Check.ElaborationCallOrder

/-!
State effects of a call that receives named variables. Access via mut or
ref may invalidate previously bound aliases, and a call returning a
reference may need an implicit copy. Both retain the storage projection.
-/

namespace MojoGrimoire.Check.CallInput

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup CallBorrow CallLive

theorem flowThrow_readonly (err : CheckError) : ReadOnly (flowThrow err) := by
  unfold flowThrow flowThrowAt flowCheckAt
  apply Preserves.get.bind
  intro s
  split <;> first | apply Preserves.pure | apply Preserves.throw

theorem copiedReceiver_readonly (sig : Signature) (self : Param) (args : List Expr) :
    ReadOnly (copiedReceiver sig self args) := by
  unfold copiedReceiver
  split
  · exact flowThrow_readonly _
  · exact Preserves.pure _

end MojoGrimoire.Check.CallInput
