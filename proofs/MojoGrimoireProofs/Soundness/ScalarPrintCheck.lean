import MojoGrimoireProofs.Soundness.ScalarDeclCheck
import MojoGrimoireProofs.Check.PrintCases
import MojoGrimoireProofs.Soundness.ScalarPrintPlaces

/-!
The checker prepares print arguments, remembers their change marks and
rechecks their delayed loads. A string literal contributes only its
text and has no delayed load. In the scalar fragment an argument changes
the checker state only in the changes it records, which invalidate no
whole variable, so the recheck succeeds whatever the marks are.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check
open ScalarCheck

namespace ScalarStmtCheck

/-- A check that rejects a local hiding a builtin can fail on its earlier
diagnostic. Success changes nothing but the changes recorded. -/
theorem rejectCalledVar_reads (prog : Program) (s : Check.State) (f : Name) (typing : CheckM Unit) :
    CheckReads (rejectCalledVar prog f typing) s (fun _ => True) := by
  unfold rejectCalledVar findVar
  apply CheckReads.bind (P := fun _ => True)
  · apply CheckReads.bind (CheckReads.get s)
    intro _ _
    exact CheckReads.pure _ trivial
  · intro _ _
    exact CheckReads.rejectMisfit _ _ _

/-- A sequence of successful element checks preserves the frame and gives
each element its own typing fact. -/
theorem mapMarks {α : Type} (xs : List α) (f : α → CheckM Nat) (s : Check.State)
    (q : α → Prop) (each : ∀ a ∈ xs, CheckReads (f a) s (fun _ => q a)) :
    CheckReads (xs.mapM f) s (fun _ => ∀ a ∈ xs, q a) := by
  induction xs with
  | nil => exact CheckReads.pure _ (by simp)
  | cons a rest ih =>
    rw [List.mapM_cons]
    apply CheckReads.bind (each a (.head _))
    intro _ qa
    apply CheckReads.bind (ih fun b mem => each b (.tail _ mem))
    intro _ qs
    exact CheckReads.pure _ fun b mem => (List.mem_cons.mp mem).elim (fun eq => eq ▸ qa) (qs b)

end ScalarStmtCheck
open ScalarStmtCheck

end MojoGrimoire.Soundness
