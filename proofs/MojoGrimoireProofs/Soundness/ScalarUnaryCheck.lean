import MojoGrimoireProofs.Soundness.ScalarCallOperand
import MojoGrimoireProofs.Soundness.ScalarCheckOperand

/-! Extracting the scalar operand types from the executable checker. -/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check
open CheckReads ScalarCheck

/-- The constraint of an operator, checked once the function is built,
reads the state. -/
theorem ScalarCheck.constraintReads (misfit : Option CheckError) (s : Check.State) :
    CheckReads (misfit.forM instThrow) s (fun _ => True) := by
  cases misfit with
  | none => exact CheckReads.pure s trivial
  | some err =>
    change CheckReads (instThrow err) s _
    unfold instThrow instCheck
    apply CheckReads.bindGet
    intro c
    split
    · exact CheckReads.fail _
    · exact CheckReads.pure s trivial

theorem ScalarCheck.unaryTyOfMethod {prog : Program} {op : UnOp} {a : Expr} {ta t : Ty}
    (value : ValueTy ta) (plain : noCast op = true) (ok : methodUnaryTy prog op a ta = .ok t) :
    unaryTy op ta = .ok t := by
  cases op <;> first
    | (rcases value with rfl | rfl | rfl
       · simpa [methodUnaryTy, invertTy, unaryTy] using ok
       · simpa [methodUnaryTy, invertTy, unaryTy] using ok
       · simp only [methodUnaryTy, invertTy] at ok; cases ok)
    | (rw [methodUnaryTy_of_not_invert prog _ a ta (by simp) (by simp)] at ok
       cases u : unaryMisfit prog _ (some ta) with
       | some err => rw [u] at ok; cases ok
       | none => rw [u] at ok; exact ok)

/-- On success, the full unary checker has checked its operand and applied
the built-in typing rule. Both the operand precheck and folded-test check
may reject before the final result. -/
theorem scalarUnaryReads {prog : Program} {P : List (Name × Ty)} {s : Check.State} {op : UnOp} {a : Expr}
    (asRef : Bool) (plain : noCast op = true) (h : opExpr prog P a = true)
    (arg : CheckReads (checkExprAs prog (!op.isArithmetic) a) {s with slotted := false}
      (ScalarTypedAs prog (Strict s) s.vars a)) :
    CheckReads (checkExprAs prog asRef (.unary op a)) s (ScalarTypedAs prog (Strict s) s.vars (.unary op a)) := by
  rw [checkExprAs]
  apply CheckReads.slotted
  apply CheckReads.bind (operandTyReads (opArg_of_expr h))
  intro form _
  apply CheckReads.bind (CheckReads.rejectMisfit _ _ _)
  intro _ _
  apply CheckReads.bind arg
  intro ta typed
  have result : CheckReads (checkedUnaryTy prog op a ta) {s with slotted := false}
      (ScalarTypedAs prog (Strict s) s.vars (.unary op a)) := by
    unfold checkedUnaryTy
    apply CheckReads.bind (CheckReads.lift _ _)
    intro t ok
    apply CheckReads.bind (constraintReads _ _)
    intro _ _
    have value := typed.valueTy (opExpr_notConstruct h)
    have reached : reachedReceiver prog ta "__bool__" a = pure [] := by
      rcases value with rfl | rfl | rfl <;> exact Check.reachedReceiver_plain prog rfl _ rfl a
    have last : CheckReads (pure t) {s with slotted := false} (ScalarTypedAs prog (Strict s) s.vars (.unary op a)) :=
      CheckReads.pure _ <| .unary typed (opExpr_notConstruct h) plain (unaryTyOfMethod value plain ok)
    rw [reached]
    split <;> exact last
  exact result

end MojoGrimoire.Soundness
