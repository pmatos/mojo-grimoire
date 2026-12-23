import MojoGrimoireProofs.Soundness.ScalarCallOperand
import MojoGrimoireProofs.Soundness.ScalarCheckOperand

/-! A scalar binary operator may pass its right operand as a read
argument and may recheck variable locations after both operands have
been checked. These checks use the frame of the original expression,
whatever changes the operands recorded. -/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check
open CheckReads

namespace ScalarCheck

theorem recheckNoLiterals {prog : Program} {P : List (Name × Ty)} {s : Check.State} {a b : Expr}
    (ha : opArg prog P a = true) (hb : opArg prog P b = true) (ka kb : Nat) :
    CheckReads (recheckLiterals prog [a,b] [ka,kb]) s (fun _ => True) := by
  rw [Check.recheckLiterals_cons prog a [b] ka [kb] (scalarLiteralLocs ha),
    Check.recheckLiterals_cons prog b [] kb [] (scalarLiteralLocs hb), Check.recheckLiterals_nil]
  exact CheckReads.pure (post := fun _ => True) _ trivial

theorem binaryTyOfMethod {prog : Program} {op : BinOp} {ta tb t : Ty}
    (value : ValueTy ta) (ok : methodBinaryTy prog op ta tb = .ok t) :
    binaryTy op ta tb = .ok t := by
  unfold methodBinaryTy at ok
  split at ok
  · contradiction
  · rcases value with rfl | rfl | rfl <;> exact ok

end ScalarCheck
end MojoGrimoire.Soundness
