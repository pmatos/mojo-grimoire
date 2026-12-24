import MojoGrimoireProofs.Check.ElaborationCallOrder

/-!
State effects of a call that receives named variables. Access via mut or
ref may invalidate previously bound aliases, and a call returning a
reference may need an implicit copy. Both retain the storage projection.
-/

namespace MojoGrimoire.Check.CallInput

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup CallBorrow CallLive

theorem copiedReceiver_readonly (sig : Signature) (self : Param) (args : List Expr) :
    ReadOnly (copiedReceiver sig self args) := by
  unfold copiedReceiver
  split
  · exact flowThrow_readonly _
  · exact Preserves.pure _

theorem ref_result_readonly (p : Program) (asRef : Bool) (sig : Signature) (xs : List Name) :
    ReadOnly (refResult p asRef sig (places xs)) := by
  have dead := flowThrow_readonly (deadUse sig (places xs))
  unfold refResult
  dsimp only
  repeat' first
    | exact dead.bind fun _ => Preserves.pure _
    | exact Preserves.pure _
    | (refine (readonly_implicit p sig.result).bind fun _ => ?_)
    | split

end MojoGrimoire.Check.CallInput
