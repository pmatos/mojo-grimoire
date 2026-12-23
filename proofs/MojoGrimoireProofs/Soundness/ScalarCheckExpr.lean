import MojoGrimoireProofs.Soundness.ScalarBinaryOperands
import MojoGrimoireProofs.Soundness.ListIndexCheck

/-! Extracting the scalar operand types and initialized reads of a
successful flow check, including the compiler's order of binary checks. -/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check
open CheckReads

namespace ScalarCheck

theorem leftTestReads {prog : Program} {P : List (Name × Ty)} {s : Check.State} {op : BinOp} {e : Expr} {t : Ty}
    (free : opArg prog P e = true) (value : ValueTy t) (same : Bool) (before after : Check.State) :
    CheckReads (leftTest prog op e t same before after) s (fun _ => True) := by
  unfold leftTest
  rcases hbt : boolTest e with _ | ⟨st, x⟩ <;>
    first | simp only [testOperand_none (boolTest_free free hbt)] | skip
  all_goals rcases value with rfl | rfl | rfl <;>
    repeat' first | exact CheckReads.pure _ trivial | exact fail _ | split

theorem sameScalar (prog : Program) (op : BinOp) (a b : Expr) {t : Ty}
    (value : ValueTy t) : sameTest prog op a b t = false := by
  rcases value with rfl | rfl | rfl <;> simp [sameTest]

end ScalarCheck

open ScalarCheck

end MojoGrimoire.Soundness
