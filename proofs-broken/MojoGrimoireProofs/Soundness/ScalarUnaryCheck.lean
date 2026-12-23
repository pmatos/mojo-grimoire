import MojoGrimoireProofs.Soundness.ScalarCallOperand
import MojoGrimoireProofs.Soundness.ScalarCheckOperand

/-! Extracting the scalar operand types from the executable checker. -/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check
open CheckReads ScalarCheck

theorem ScalarCheck.unaryTyOfMethod {prog : Program} {op : UnOp} {a : Expr} {ta t : Ty}
    (value : ValueTy ta) (ok : methodUnaryTy prog op a ta = .ok t) :
    unaryTy op ta = .ok t := by
  cases op <;> first
    | (rcases value with rfl | rfl | rfl
       · simpa [methodUnaryTy, invertTy, unaryTy] using ok
       · simpa [methodUnaryTy, invertTy, unaryTy] using ok
       · simp only [methodUnaryTy, invertTy] at ok; cases ok)
    | (rw [methodUnaryTy_of_not_invert prog _ a ta (by decide)] at ok
       cases u : unaryMisfit prog _ (some ta) with
       | some err => rw [u] at ok; cases ok
       | none => rw [u] at ok; exact ok)

/-- On success, the full unary checker has checked its operand and applied
the built-in typing rule. Both the operand precheck and folded-test check
may reject before the final result. -/
theorem scalarUnaryReads {prog : Program} {P : List (Name × Ty)} {s : Check.State} {op : UnOp} {a : Expr}
    (asRef : Bool) (h : opExpr prog P a = true)
    (arg : CheckReads (checkExprAs prog (op != .neg) a) s (ScalarTypedAs prog (Strict s) s.vars a)) :
    CheckReads (checkExprAs prog asRef (.unary op a)) s (ScalarTypedAs prog (Strict s) s.vars (.unary op a)) := by
  rw [checkExprAs]
  apply CheckReads.bind (operandTyReads (opArg_of_expr h))
  intro form _
  apply CheckReads.bind (CheckReads.rejectMisfit _ _ _)
  intro _ _
  apply CheckReads.bind arg
  intro ta typed
  have result : CheckReads (Check.lift (methodUnaryTy prog op a ta)) s
      (ScalarTypedAs prog (Strict s) s.vars (.unary op a)) :=
    (CheckReads.lift s _).weaken fun _ ok =>
      .unary typed (opExpr_notConstruct h)
        (unaryTyOfMethod (typed.valueTy (opExpr_notConstruct h)) ok)
  dsimp only
  split
  · exact CheckReads.bind (CheckReads.rejectFolded _) (fun _ _ => result)
  · exact result

end MojoGrimoire.Soundness
