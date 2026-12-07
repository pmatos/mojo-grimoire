import MojoGrimoire.Soundness.CheckerReads
import MojoGrimoire.Soundness.ScalarProgram

/-! Reading scalar operand forms in the executable checker. -/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check
open CheckReads

namespace ScalarCheck

mutual
theorem scalarGetterCleanup (prog : Program) {e : Expr} (h : scalarExpr e = true) :
    getterHasCleanup prog e = false := by
  match e with
  | .int _ | .bool _ | .place (.var _) => rfl
  | .call f args =>
    simp [getterHasCleanup, scalarGettersCleanup prog (es := args) (scalarCall_args h)]
  | .unary _ _ | .binary .. => rfl
  | .place (.field ..) | .place (.index ..) | .place (.transferred _) | .str _ | .transfer _
  | .copy _ | .method .. | .list .. | .listInit .. | .withDrops .. | .temp .. => simp [scalarExpr] at h
termination_by structural e

theorem scalarGettersCleanup (prog : Program) {es : List Expr} (h : scalarArgs es = true) :
    gettersHaveCleanup prog es = false := by
  match es with
  | [] => rfl
  | e :: es =>
    obtain ⟨he, hes⟩ := Bool.and_eq_true_iff.mp h
    simp [gettersHaveCleanup, scalarGetterCleanup prog he, scalarGettersCleanup prog hes]
termination_by structural es
end

mutual
theorem scalarExprDrops {e : Expr} (h : scalarExpr e = true) : exprDrops e = [] := by
  match e with
  | .int _ | .bool _ | .place (.var _) => rfl
  | .call f args => simp [exprDrops, scalarExprsDrops (es := args) (scalarCall_args h)]
  | .unary _ a => simp [exprDrops, scalarExprDrops (e := a) h]
  | .binary _ a b =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    simp [exprDrops, scalarExprDrops ha, scalarExprDrops hb]
  | .place (.field ..) | .place (.index ..) | .place (.transferred _) | .str _ | .transfer _
  | .copy _ | .method .. | .list .. | .listInit .. | .withDrops .. | .temp .. => simp [scalarExpr] at h
termination_by structural e

theorem scalarExprsDrops {es : List Expr} (h : scalarArgs es = true) : exprsDrops es = [] := by
  match es with
  | [] => rfl
  | e :: es =>
    obtain ⟨he, hes⟩ := Bool.and_eq_true_iff.mp h
    simp [exprsDrops, scalarExprDrops he, scalarExprsDrops hes]
termination_by structural es
end

/-- Tracking the use of a getter or its assignment target does not change
a scalar expression check whose calls run no code of a struct: no call in
it reads a getter late. -/
theorem scalarExprModes {prog : Program} {e : Expr} (free : callsFree prog e = true)
    (h : scalarExpr e = true) (ref late : Bool) (target : Option Place) (arg : Bool) :
    checkExprAs prog ref e late target arg = checkExprAs prog ref e := by
  cases e using scalarExpr_induct with
  | case1 | case2 | case3 | case5 => rw [checkExprAs, checkExprAs]
  | case4 f =>
    rw [checkExprAs.eq_def, checkExprAs.eq_def]
    simp only [finishCall, lateGetter_free (callsFree_call free).1, Bool.and_false]
  | case6 op a b =>
    have ha := (Bool.and_eq_true_iff.mp h).1
    rw [checkExprAs, checkExprAs] <;>
      (intro t es eq; rw [(Expr.binary.inj eq).2.1] at ha; cases ha)
  | case7 _ other => simp [other] at h

theorem formTyReads {prog : Program} {s : Check.State} {e : Expr}
    (scalar : scalarExpr e = true) :
    CheckReads (operandTy.formTy prog e) s (fun _ => True) := by
  induction e using scalarExpr_induct with
  | case1 => rw [operandTy.formTy]; exact CheckReads.pure _ trivial
  | case2 => rw [operandTy.formTy]; exact CheckReads.pure _ trivial
  | case3 x =>
    rw [operandTy.formTy, placeTy]
    apply CheckReads.bind (P := fun _ => True)
    · apply CheckReads.bind (P := fun _ => True)
      · unfold Check.lookup findVar
        apply CheckReads.bind (P := fun _ => True)
        · apply CheckReads.bind (get s); intro _ _; exact CheckReads.pure _ trivial
        · intro found _
          cases found with
          | none => exact fail _
          | some v => exact CheckReads.pure _ trivial
      · intro _ _; exact CheckReads.pure _ trivial
    · intro _ _; exact CheckReads.pure _ trivial
  | case4 f =>
    rw [operandTy.formTy]
    unfold findVar
    apply CheckReads.bind (P := fun _ => True)
    · exact CheckReads.bind (get s) fun _ _ => CheckReads.pure _ trivial
    · intro _ _
      split <;> exact CheckReads.pure _ trivial
  | case5 => rw [operandTy.formTy]; exact CheckReads.pure _ trivial
  | case6 op a b iha ihb =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp scalar
    rw [operandTy.formTy]
    split
    · apply CheckReads.bind (ihb hb)
      intro t _
      split
      · exact CheckReads.pure _ trivial
      · apply CheckReads.bind (iha ha)
        intro _ _
        exact CheckReads.pure _ trivial
    · exact CheckReads.pure _ trivial
  | case7 _ other => simp [other] at scalar

theorem operandTyReads {prog : Program} {s : Check.State} {e : Expr}
    (scalar : scalarExpr e = true) :
    CheckReads (operandTy prog e) s (fun _ => True) :=
  catchAll (formTyReads scalar) (fun _ => CheckReads.pure _ trivial)

theorem scalarEmptyList {e : Expr} (h : scalarExpr e = true) : emptyList e = false := by
  cases e <;> first | rfl | cases h

/-- The test of an operand by the `__bool__` of a struct that the program
does not declare checks nothing: a call `S.__bool__(e)` is an ordinary
call. -/
theorem testOperand_none {prog : Program} {s : Name} (none : findStruct prog s = .none) (e : Expr)
    (isLeft : Bool) (pass : Option (Ty × Check.State × Check.State)) :
    testOperand prog s e isLeft pass = pure () := by
  simp [testOperand, none]

/-- The struct whose `__bool__` an operand whose calls run no code of a
struct would test is not one of the program's. -/
theorem boolTest_free {prog : Program} {e x : Expr} {s : Name} (free : callsFree prog e = true)
    (h : boolTest e = some (s, x)) : findStruct prog s = .none := by
  unfold boolTest at h
  split at h
  · rename_i f y
    split at h
    · rename_i hm
      cases h
      exact methodStruct_free (callsFree_call free).1 hm
    · cases h
  · cases h

theorem scalarOperandFit {e : Expr} (h : scalarExpr e = true)
    (prog : Program) (op : BinOp) (t : Option Ty) (left : Bool) :
    operandFit prog op e t left = pure none := by cases e <;> first | rfl | cases h

theorem scalarHeldCopy {e : Expr} (h : scalarExpr e = true) (prog : Program) :
    heldCopy prog e = pure false := by cases e <;> first | rfl | cases h

theorem scalarHeldLeft {a : Expr} (ha : scalarExpr a = true) (prog : Program) (op : BinOp)
    (b : Expr) : heldLeft prog op a b = pure none := by
  simp [heldLeft, scalarHeldCopy ha, apply_ite]

theorem scalarKeepsBefore {a b : Expr} (ha : scalarExpr a = true) (hb : scalarExpr b = true)
    (prog : Program) (op : BinOp) : keepsBefore prog op a b = pure false := by
  simp [keepsBefore, scalarHeldCopy ha, scalarHeldCopy hb, scalarEmptyList ha, scalarEmptyList hb]

theorem scalarBoolRhsMisfit {b : Expr} (hb : scalarExpr b = true) (prog : Program) (op : BinOp)
    (a : Expr) : boolRhsMisfit prog op a b = pure none := by
  cases b <;> first | rfl | cases hb

theorem scalarReturnsRef {prog : Program} (fragment : ScalarFunctions prog) {e : Expr}
    (free : callsFree prog e = true) (h : scalarExpr e = true) : returnsRef prog e = pure false := by
  cases e <;> first | rfl | (solve | cases h) | simp only [returnsRef, fragment.refFree (callsFree_call free).1]

theorem scalarCopiedValue {prog : Program} (fragment : ScalarFunctions prog) {e : Expr}
    (free : callsFree prog e = true) (h : scalarExpr e = true) : ∃ copy : Bool, copiedValue prog e = pure copy := by
  cases e <;> first | exact ⟨_, rfl⟩ | (solve | cases h) | skip
  rename_i f args
  refine ⟨false, ?_⟩
  simp only [copiedValue, fragment.refFree (callsFree_call free).1, ite_self]
  rfl

theorem candidateReads {e : Expr} (scalar : scalarExpr e = true)
    (prog : Program) (s : Check.State) :
    CheckReads (lackingTy.candidate prog (operandTy prog) e) s (fun _ => True) := by
  induction e using scalarExpr_induct with
  | case1 | case2 | case3 | case4 | case5 =>
    rw [lackingTy.candidate] <;> try (solve | simp)
    exact CheckReads.bind (operandTyReads scalar) (fun _ _ => CheckReads.pure _ trivial)
  | case6 op a b iha ihb =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp scalar
    rw [lackingTy.candidate]
    split
    · split
      · apply CheckReads.bind (iha ha)
        intro r _; cases r
        · exact CheckReads.pure _ trivial
        · exact ihb hb
      · apply CheckReads.bind (ihb hb)
        intro r _; cases r
        · exact CheckReads.pure _ trivial
        · exact iha ha
    · exact CheckReads.bind (operandTyReads scalar) (fun _ _ => CheckReads.pure _ trivial)
  | case7 _ other => simp [other] at scalar

theorem scalarLackingReads {e : Expr} (scalar : scalarExpr e = true)
    (prog : Program) (s : Check.State) :
    CheckReads (lackingTy prog (operandTy prog) e) s (fun _ => True) := by
  unfold lackingTy
  apply CheckReads.bind (candidateReads scalar prog s)
  intro r _; cases r
  · exact CheckReads.pure _ trivial
  · exact CheckReads.bind (operandTyReads scalar) (fun _ _ => CheckReads.pure _ trivial)

theorem scalarBeforeMisfit {a b : Expr} (ha : scalarExpr a = true) (hb : scalarExpr b = true)
    (prog : Program) (s : Check.State) (op : BinOp) :
    CheckReads (Before.operandMisfit prog op a b) s (fun _ => True) := by
  by_cases left : intLiteral a = true <;>
    by_cases logic : (op == .and || op == .or) = true <;>
    simp only [Before.operandMisfit, left, logic, ↓reduceIte, pure_bind] <;>
    repeat' first
      | exact CheckReads.pure _ trivial
      | apply CheckReads.bind (scalarLackingReads ha prog s); intro _ _
      | apply CheckReads.bind (scalarLackingReads hb prog s); intro _ _
      | apply CheckReads.bind (operandTyReads (prog := prog) ha); intro _ _
      | apply CheckReads.bind (operandTyReads (prog := prog) hb); intro _ _
      | split

theorem scalarOperandMisfit {a b : Expr} (ha : scalarExpr a = true) (hb : scalarExpr b = true)
    (prog : Program) (s : Check.State) (op : BinOp) :
    CheckReads (operandMisfit prog op a b) s (fun _ => True) := by
  unfold operandMisfit
  simp only [scalarKeepsBefore ha hb, pure_bind]
  split
  · exact scalarBeforeMisfit ha hb prog s op
  · simp only [scalarOperandFit ha, scalarOperandFit hb, pure_bind]
    repeat' first
      | exact CheckReads.pure _ trivial
      | apply CheckReads.bind (operandTyReads (prog := prog) ha); intro _ _
      | apply CheckReads.bind (operandTyReads (prog := prog) hb); intro _ _
      | split

theorem scalarLeftLacks {a : Expr} (ha : scalarExpr a = true)
    (prog : Program) (s : Check.State) (op : BinOp) :
    CheckReads (leftLacks prog op a) s (fun _ => True) := by
  unfold leftLacks
  split
  · split
    · exact CheckReads.pure _ trivial
    · exact CheckReads.bind (scalarLackingReads ha prog s) (fun _ _ => CheckReads.pure _ trivial)
  · exact CheckReads.pure _ trivial

theorem scalarByRef {a b : Expr} (ha : scalarExpr a = true) (hb : scalarExpr b = true)
    (prog : Program) (s : Check.State) (op : BinOp) (left : Bool) :
    CheckReads (byRef prog op a b left) s (fun _ => True) := by
  unfold byRef
  simp only [scalarKeepsBefore ha hb, scalarKeepsBefore hb ha, ite_self, pure_bind, Bool.false_eq_true,
    ↓reduceIte]
  split
  · exact CheckReads.pure _ trivial
  · apply CheckReads.bind (operandTyReads ha)
    intro t _
    simp only [scalarOperandFit hb, pure_bind]
    split <;> exact CheckReads.pure _ trivial

theorem scalarReadsSelf {a : Expr} (ha : scalarExpr a = true)
    (prog : Program) (s : Check.State) (op : BinOp) :
    CheckReads (readsSelf prog op a) s (fun _ => True) := by
  unfold readsSelf
  split
  · exact CheckReads.bind (operandTyReads ha) (fun _ _ => CheckReads.pure _ trivial)
  · exact CheckReads.pure _ trivial

end ScalarCheck
end MojoGrimoire.Soundness
