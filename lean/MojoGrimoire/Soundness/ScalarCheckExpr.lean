import MojoGrimoire.Soundness.ScalarBinaryOperands

/-! Extracting the scalar operand types and initialized reads of a
successful flow check, including the compiler's order of binary checks. -/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check
open CheckReads

namespace ScalarCheck

theorem leftTestReads {prog : Program} {s : Check.State} {op : BinOp} {e : Expr} {t : Ty}
    (free : callsFree prog e = true) (value : ValueTy t) (same : Bool) (before after : Check.State) :
    CheckReads (leftTest prog op e t same before after) s (fun _ => True) := by
  unfold leftTest
  rcases hbt : boolTest e with _ | ⟨st, x⟩ <;>
    first | simp only [testOperand_none (boolTest_free free hbt)] | skip
  all_goals rcases value with rfl | rfl | rfl <;>
    repeat' first | exact CheckReads.pure _ trivial | exact fail _ | split

theorem scalarRightParam (op : BinOp) (a b : Expr) {t : Ty} (value : ValueTy t) :
    rightParam op a b t = if intLiteral a && op != .and && op != .or then
      some (.overload (binaryMethod op), ⟨.read, "rhs", .int⟩) else none := by
  unfold rightParam
  split
  · rfl
  · rcases value with rfl | rfl | rfl <;> rfl

theorem sameScalar (prog : Program) (op : BinOp) (a b : Expr) {t : Ty}
    (value : ValueTy t) : sameTest prog op a b t = false := by
  rcases value with rfl | rfl | rfl <;> simp [sameTest]

theorem requireCopyReads (prog : Program) (s : Check.State) (t : Ty) :
    CheckReads (requireImplicitCopy prog t) s (fun _ => True) := by
  unfold requireImplicitCopy
  apply CheckReads.bindGet
  intro _
  split
  · exact fail _
  · exact CheckReads.pure _ trivial

end ScalarCheck

open ScalarCheck

/-- The selected right-operand path preserves the frame whenever its operand
check does. Both source logical operators and arithmetic use this fact. -/
theorem ScalarCheck.binaryOperandReads {prog : Program} {s : Check.State} {op : BinOp} {a b : Expr}
    (fragment : ListFunctions prog) (fa : callsFree prog a = true) (fb : callsFree prog b = true)
    (ha : scalarExpr a = true) (hb : scalarExpr b = true)
    (locals : ∀ v ∈ s.vars, ScalarAccess v.access)
    (va : ∀ ref, CheckReads (checkExprAs prog ref a) s (ScalarTypedAs prog (Strict s) s.vars a))
    (vb : ∀ ref, CheckReads (checkExprAs prog ref b) s (ScalarTypedAs prog (Strict s) s.vars b))
    (own : CheckM Unit) (right : CheckM Ty → CheckM Ty)
    (wrap : ∀ {x : CheckM Ty} {P}, CheckReads x s P → CheckReads (right x) s P) :
    CheckReads (checkBinary prog op a b (typeArg prog a) (typeArg prog b) (checkExprAs prog · a)
      (checkExprAs prog · b) own (fun fit prm => do let _ ← checkArg prog fit (binaryMethod op) prm .operand b)
      right) s (ScalarTypedAs prog (Strict s) s.vars (.binary op a b)) := by
  unfold checkBinary
  apply CheckReads.bindGet
  intro c0
  have notSimd : typedSimdLeft prog op a b = pure false := by
    cases a <;> first | rfl | cases ha
  simp only [notSimd, pure_bind, Bool.false_eq_true, ↓reduceIte, ite_self, scalarHeldLeft ha]
  apply CheckReads.typedFirst
  apply CheckReads.bind (scalarLeftLacks ha prog s op)
  intro left _
  apply CheckReads.bind (CheckReads.rejectMisfit _ _ _)
  intro _ _
  apply CheckReads.bind (scalarOperandMisfit ha hb prog s op)
  intro misfit _
  rw [scalarBoolRhsMisfit hb, pure_bind]
  apply CheckReads.bind (CheckReads.rejectMisfit _ _ _)
  intro _ _
  simp only [rightParamOf, scalarKeepsBefore ha hb, pure_bind, Bool.false_eq_true, ↓reduceIte]
  apply CheckReads.bindGet
  intro c1
  apply CheckReads.bind (scalarReadsSelf ha prog s op)
  intro self _
  apply CheckReads.bind (scalarByRef ha hb prog s op _)
  intro ref _
  apply CheckReads.bind (va _)
  intro ta typed
  apply CheckReads.bindGet
  intro c2
  obtain ⟨copy,hcopy⟩ := scalarCopiedValue fragment fa ha
  -- The checker tests these two constructors before its list-only paths.
  have ordinary : heldLeft.match_1 (fun _ => Bool) b (fun _ _ => true) (fun _ => false) = false := by
    cases b <;> first | rfl | cases hb
  have scalarTy : checkBinary.match_1 (fun _ => Bool) ta (fun _ => true) (fun _ => false) = false := by
    rcases typed.valueTy with ht | ht | ht <;> rw [ht] <;> rfl
  simp only [ordinary, scalarTy, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    sameScalar prog op a b typed.valueTy, copiedLate, Bool.false_or, pure_bind,
    hcopy, scalarReturnsRef fragment fb hb, scalarRightParam op a b typed.valueTy, leftConvention]
  cases (intLiteral a && op != .and && op != .or) <;>
    cases (op == .and || op == .or) <;> cases copy <;>
    simp only [Bool.false_eq_true, ↓reduceIte,
      Bool.not_false, Bool.and_true, bind_assoc, pure_bind, bind_pure, Bool.or_false] <;>
    repeat' first
      | with_reducible apply wrap
      | with_reducible exact scalarCheckedBinary _ _ fragment fa fb ha hb locals (va true) (vb true) typed (by assumption)
      | with_reducible apply CheckReads.bind (requireCopyReads prog s ta); intro _ _
      | refine CheckReads.bind (leftTestReads fa typed.valueTy false _ _) fun _ _ => ?_
      | with_reducible apply CheckReads.bind (markReads s); intro _ _
      | with_reducible apply CheckReads.bind (scalarArgument fragment fb hb (prm := ⟨.read, "rhs", .int⟩) rfl
          (.overload (binaryMethod op)) (binaryMethod op) .operand vb); rintro _ ⟨_, _⟩
      | with_reducible apply CheckReads.bind (scalarByRef hb ha prog s op true); intro _ _
      | with_reducible apply CheckReads.bind (vb _); intro _ _

/-- A source frame contains no hidden temporary cells. A source
short-circuit operation therefore checks its right operand directly. -/
theorem ScalarCheck.sourceLogicTemps {prog : Program} {s : Check.State} {op : BinOp} {a b : Expr}
    {x : CheckM Ty} {P} (hb : scalarExpr b = true) (noTemps : s.vars.any (isTempName ·.name) = false) (h : CheckReads x s P) :
    CheckReads (checkLogicTemps prog op a b [] [] x) s P := by
  unfold checkLogicTemps
  apply CheckReads.bindGet
  intro c
  dsimp only
  simp only [List.nil_append, scalarExprDrops hb, List.map_nil, List.isEmpty_nil, noTemps, Bool.not_false, Bool.and_self, ↓reduceIte]
  exact h

/-- In a scalar source frame, a successful binary check supplies the two
operand derivations and the operator's scalar result. -/
theorem scalarBinaryReads {prog : Program} {s : Check.State} {op : BinOp} {a b : Expr}
    (asRef : Bool) (fragment : ListFunctions prog) (noTemps : s.vars.any (isTempName ·.name) = false)
    (locals : ∀ v ∈ s.vars, ScalarAccess v.access) (fa : callsFree prog a = true)
    (fb : callsFree prog b = true) (ha : scalarExpr a = true) (hb : scalarExpr b = true)
    (va : ∀ ref, CheckReads (checkExprAs prog ref a) s (ScalarTypedAs prog (Strict s) s.vars a))
    (vb : ∀ ref, CheckReads (checkExprAs prog ref b) s (ScalarTypedAs prog (Strict s) s.vars b)) :
    CheckReads (checkExprAs prog asRef (.binary op a b)) s (ScalarTypedAs prog (Strict s) s.vars (.binary op a b)) := by
  rw [checkExprAs, checkBinaryTemps]
  dsimp only
  split
  · exact binaryOperandReads fragment fa fb ha hb locals va vb _ _ (sourceLogicTemps hb noTemps)
  · have delayed (e : Expr) (f : callsFree prog e = true) (h : scalarExpr e = true) :
        (fun r => checkExprAs prog r e true) = (fun r => checkExprAs prog r e) :=
      funext (fun r => scalarExprModes f h r true none false)
    rw [delayed a fa ha, delayed b fb hb]
    apply CheckReads.bind (binaryOperandReads fragment fa fb ha hb locals va vb _ _ id)
    intro t typed
    have clean : gettersHaveCleanup prog [a,b] = false :=
      scalarGettersCleanup prog (by simp [scalarArgs, ha, hb])
    simp only [finishGetterLoads, clean, Bool.false_eq_true, ↓reduceIte, pure_bind]
    exact CheckReads.pure _ typed
  case x_1 =>
    intro t es eq
    have same := Expr.binary.inj eq
    rw [same.2.1] at ha
    cases ha

/-- In either phase, reachable or not, the checker derives a scalar
expression at its returned type and preserves the whole frame. The
derivation initializes its variables where the checker validates
ownership. This holds in both reference modes, at every stage and
irrespective of which implicit copies it checks. -/
theorem checkedScalarExpr {prog : Program} {s : Check.State} {e : Expr} {L : List Name}
    (mode : ScalarMode s) (fragment : ListFunctions prog) (noTemps : s.vars.any (isTempName ·.name) = false)
    (locals : LocalVars L s.vars) (free : callsFree prog e = true) (scalar : scalarExpr e = true)
    (avoid : avoids prog L e = true) (asRef : Bool) :
    CheckReads (checkExprAs prog asRef e) s (ScalarTypedAs prog (Strict s) s.vars e) := by
  induction e using scalarExpr_induct generalizing asRef with
  | case1 n => rw [checkExprAs]; exact CheckReads.pure _ (.int n)
  | case2 b => rw [checkExprAs]; exact CheckReads.pure _ (.bool b)
  | case3 x => exact variableUse mode locals (by simpa [avoids] using avoid) asRef
  | case4 f args ih =>
    exact checkedCallOperand mode fragment locals free scalar avoid
      (fun a mem ha => ih a mem ((callsFree_call free).2 a mem) (scalarArgs_mem (scalarCall_args scalar) mem) ha)
      asRef false none false
  | case5 op a ih =>
    exact scalarUnaryReads asRef scalar
      (ih (by simpa only [callsFree] using free) scalar (by simpa [avoids] using avoid) _)
  | case6 op a b iha ihb =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp scalar
    obtain ⟨fa,fb⟩ := Bool.and_eq_true_iff.mp (by simpa only [callsFree] using free)
    obtain ⟨va, vb⟩ := Bool.and_eq_true_iff.mp (by simpa [avoids] using avoid)
    exact scalarBinaryReads asRef fragment noTemps (fun v mem => (locals v mem).1) fa fb ha hb
      (iha fa ha va) (ihb fb hb vb)
  | case7 _ other => simp [other] at scalar

end MojoGrimoire.Soundness
