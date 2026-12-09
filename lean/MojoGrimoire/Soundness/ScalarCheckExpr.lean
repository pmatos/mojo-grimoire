import MojoGrimoire.Soundness.ScalarBinaryOperands
import MojoGrimoire.Soundness.ListIndexCheck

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
theorem ScalarCheck.binaryOperandReads {prog : Program} {L : List Name} {P : List (Name × Ty)} {s : Check.State}
    {op : BinOp} {a b : Expr} (fragment : OpFunctions prog) (ha : opExpr prog P a = true)
    (hb : opExpr prog P b = true) (locals : LocalVars L P s.vars)
    (va : ∀ ref, CheckReads (checkExprAs prog ref a) s (ScalarTypedAs prog (Strict s) s.vars a))
    (vb : ∀ ref, CheckReads (checkExprAs prog ref b) s (ScalarTypedAs prog (Strict s) s.vars b))
    (own : CheckM Unit) (right : CheckM Ty → CheckM Ty)
    (wrap : ∀ {x : CheckM Ty} {P}, CheckReads x s P → CheckReads (right x) s P) :
    CheckReads (checkBinary prog op a b (typeArg prog a) (typeArg prog b) (checkExprAs prog · a)
      (checkExprAs prog · b) own (fun fit prm => do let _ ← checkArg prog fit (binaryMethod op) prm .operand b)
      right) s (ScalarTypedAs prog (Strict s) s.vars (.binary op a b)) := by
  have nca := opExpr_notConstruct ha
  have fa := opArg_of_expr ha
  have fb := opArg_of_expr hb
  unfold checkBinary
  apply CheckReads.bindGet
  intro c0
  have notSimd : typedSimdLeft prog op a b = pure false := by
    cases a <;> first | rfl | simp [opExpr] at ha
  simp only [notSimd, pure_bind, Bool.false_eq_true, ↓reduceIte, ite_self, scalarHeldLeft fa fb]
  apply CheckReads.typedFirst
  apply CheckReads.bind (scalarLeftLacks fa s op)
  intro left _
  apply CheckReads.bind (CheckReads.rejectMisfit _ _ _)
  intro _ _
  apply CheckReads.bind (scalarOperandMisfit fa fb s op)
  intro misfit _
  rw [scalarBoolRhsMisfit fb, pure_bind]
  apply CheckReads.bind (CheckReads.rejectMisfit _ _ _)
  intro _ _
  simp only [rightParamOf, scalarKeepsBefore fa fb, pure_bind, Bool.false_eq_true, ↓reduceIte]
  apply CheckReads.bindGet
  intro c1
  apply CheckReads.bind (scalarReadsSelf fa s op)
  intro self _
  apply CheckReads.bind (scalarByRef fa fb s op _)
  intro ref _
  apply CheckReads.bind (va _)
  intro ta typed
  apply CheckReads.bindGet
  intro c2
  obtain ⟨copy,hcopy⟩ := scalarCopiedValue fragment fa
  -- The checker tests these two constructors before its list-only paths.
  have ordinary : heldLeft.match_1 (fun _ => Bool) b (fun _ _ => true) (fun _ => false) = false := by
    cases b <;> first | rfl | simp [opExpr] at hb
  have scalarTy : checkBinary.match_1 (fun _ => Bool) ta (fun _ => true) (fun _ => false) = false := by
    rcases typed.valueTy nca with ht | ht | ht <;> rw [ht] <;> rfl
  simp only [ordinary, scalarTy, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    sameScalar prog op a b (typed.valueTy nca), copiedLate, Bool.false_or, pure_bind,
    hcopy, scalarReturnsRef fragment fb, scalarRightParam op a b (typed.valueTy nca), leftConvention]
  cases (intLiteral a && op != .and && op != .or) <;>
    cases (op == .and || op == .or) <;> cases copy <;>
    simp only [Bool.false_eq_true, ↓reduceIte,
      Bool.not_false, Bool.and_true, bind_assoc, pure_bind, bind_pure, Bool.or_false] <;>
    repeat' first
      | with_reducible apply wrap
      | with_reducible exact scalarCheckedBinary _ _ fragment ha hb typed (by assumption)
      | with_reducible apply CheckReads.bind (requireCopyReads prog s ta); intro _ _
      | refine CheckReads.bind (leftTestReads fa (typed.valueTy nca) false _ _) fun _ _ => ?_
      | with_reducible apply CheckReads.bind (markReads s); intro _ _
      | with_reducible apply CheckReads.bind (scalarArgument fragment locals fb (prm := ⟨.read, "rhs", .int⟩)
          (ArgParam.scalar rfl) (.overload (binaryMethod op)) (binaryMethod op) .operand
          (fun m => nomatch m) vb); rintro _ ⟨_, _⟩
      | with_reducible apply CheckReads.bind (scalarByRef fb fa s op true); intro _ _
      | with_reducible apply CheckReads.bind (vb _); intro _ _

/-- A source frame contains no hidden temporary cells. A source
short-circuit operation therefore checks its right operand directly. -/
theorem ScalarCheck.sourceLogicTemps {prog : Program} {P : List (Name × Ty)} {s : Check.State} {op : BinOp}
    {a b : Expr} {x : CheckM Ty} {Q} (hb : opArg prog P b = true) (noTemps : s.vars.any (isTempName ·.name) = false) (h : CheckReads x s Q) :
    CheckReads (checkLogicTemps prog op a b [] [] x) s Q := by
  unfold checkLogicTemps
  apply CheckReads.bindGet
  intro c
  dsimp only
  simp only [List.nil_append, scalarExprDrops hb, List.map_nil, List.isEmpty_nil, noTemps, Bool.not_false, Bool.and_self, ↓reduceIte]
  exact h

/-- In a source frame of the fragment, a successful binary check supplies
the two operand derivations and the operator's scalar result. -/
theorem scalarBinaryReads {prog : Program} {L : List Name} {P : List (Name × Ty)} {s : Check.State} {op : BinOp}
    {a b : Expr} (asRef : Bool) (fragment : OpFunctions prog) (noTemps : s.vars.any (isTempName ·.name) = false)
    (locals : LocalVars L P s.vars) (ha : opExpr prog P a = true) (hb : opExpr prog P b = true)
    (va : ∀ ref, CheckReads (checkExprAs prog ref a) s (ScalarTypedAs prog (Strict s) s.vars a))
    (vb : ∀ ref, CheckReads (checkExprAs prog ref b) s (ScalarTypedAs prog (Strict s) s.vars b)) :
    CheckReads (checkExprAs prog asRef (.binary op a b)) s (ScalarTypedAs prog (Strict s) s.vars (.binary op a b)) := by
  rw [checkExprAs, checkBinaryTemps]
  dsimp only
  split
  · exact binaryOperandReads fragment ha hb locals va vb _ _ (sourceLogicTemps (opArg_of_expr hb) noTemps)
  · have delayed (e : Expr) (h : opExpr prog P e = true) :
        (fun r => checkExprAs prog r e true) = (fun r => checkExprAs prog r e) :=
      funext (fun r => scalarExprModes (opArg_of_expr h) r true none false)
    rw [delayed a ha, delayed b hb]
    apply CheckReads.bind (binaryOperandReads fragment ha hb locals va vb _ _ id)
    intro t typed
    have clean : gettersHaveCleanup prog [a,b] = false :=
      scalarGettersCleanup prog (P := P) (by simp [opArgs, opArg_of_expr ha, opArg_of_expr hb])
    simp only [finishGetterLoads, clean, Bool.false_eq_true, ↓reduceIte, pure_bind]
    exact CheckReads.pure _ typed
  case x_1 =>
    intro t es eq
    have same := Expr.binary.inj eq
    rw [same.2.1] at ha
    simp [opExpr] at ha

/-- In either phase, reachable or not, the checker derives an argument of
the fragment at its returned type and preserves the whole frame. The
derivation initializes its variables where the checker validates
ownership. This holds in both reference modes, at every stage and
irrespective of which implicit copies it checks. -/
theorem checkedFieldArg {prog : Program} {s : Check.State} {L : List Name} {P : List (Name × Ty)}
    (mode : ScalarMode s) (fragment : OpFunctions prog) (noTemps : s.vars.any (isTempName ·.name) = false)
    (locals : LocalVars L P s.vars) : ∀ (e : Expr), opArg prog P e = true → opListUses prog L e = true →
      ∀ asRef, CheckReads (checkExprAs prog asRef e) s (ScalarTypedAs prog (Strict s) s.vars e) := by
  suffices bounded : ∀ n (s : Check.State), ScalarMode s → s.vars.any (isTempName ·.name) = false →
      LocalVars L P s.vars → ∀ (e : Expr), sizeOf e < n → opArg prog P e = true → opListUses prog L e = true →
      ∀ asRef, CheckReads (checkExprAs prog asRef e) s (ScalarTypedAs prog (Strict s) s.vars e) from
    fun e => bounded _ s mode noTemps locals e (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro _ _ _ _ e lt; omega
  | succ n ih =>
    intro s mode noTemps locals e lt h avoid asRef
    rcases opArg_cases h with ⟨n, rfl⟩ | ⟨b, rfl⟩ | ⟨p, rfl⟩ | ⟨f, args, rfl, -, fields⟩ |
      ⟨op, a, rfl, ha⟩ | ⟨op, a, b, rfl, ha, hb⟩
    · rw [Check.checkExprAs_int]; exact CheckReads.pure _ (.int n)
    · rw [Check.checkExprAs_bool]; exact CheckReads.pure _ (.bool b)
    · cases p with
      | var y => exact variableUse mode locals (by simpa [opListUses] using avoid) (by simpa [opArg, opExpr] using h) asRef
      | field q g => exact fieldUse (Strict s) locals (by simpa [opArg, opExpr] using h) asRef false none false
      | index q i =>
        cases q with
        | var x =>
          simp only [opArg, opExpr, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
          simp only [opListUses, Bool.and_eq_true, List.contains_iff_mem] at avoid
          simp only [Expr.place.sizeOf_spec, Place.index.sizeOf_spec] at lt
          apply checkedListElement mode locals avoid.1 h.1
          · intro t es eq; subst i; simp [opExpr] at h
          · intro str eq; subst i; simp [opExpr] at h
          · exact ih (TypeCleanup.indexStateOf s) ⟨mode.phase, mode.quiet⟩ noTemps locals i (by omega)
              (opArg_of_expr h.2) avoid.2
        | _ => simp [opArg, opExpr, fieldRead] at h
      | transferred q => simp [opArg, opExpr, fieldRead] at h
    · have fieldsAll : ∀ a ∈ args, opArg prog P a = true := by
        rw [opArgs_eq_all, List.all_eq_true] at fields
        exact fields
      simp only [Expr.call.sizeOf_spec] at lt
      exact checkedCallOperand mode fragment locals h avoid
        (fun a mem ha => ih s mode noTemps locals a (by have := List.sizeOf_lt_of_mem mem; omega) (fieldsAll a mem) ha)
        asRef false none false
    · simp only [Expr.unary.sizeOf_spec] at lt
      exact scalarUnaryReads asRef ha (ih s mode noTemps locals a (by omega) (opArg_of_expr ha)
        (by simpa [opListUses] using avoid) _)
    · simp only [Expr.binary.sizeOf_spec] at lt
      obtain ⟨va, vb⟩ := Bool.and_eq_true_iff.mp (by simpa [opListUses] using avoid)
      exact scalarBinaryReads asRef fragment noTemps locals ha hb
        (ih s mode noTemps locals a (by omega) (opArg_of_expr ha) va)
        (ih s mode noTemps locals b (by omega) (opArg_of_expr hb) vb)

/-- In either phase, reachable or not, the checker derives an expression
of the fragment at its returned type and preserves the whole frame. -/
theorem checkedScalarExpr {prog : Program} {s : Check.State} {e : Expr} {L : List Name} {P : List (Name × Ty)}
    (mode : ScalarMode s) (fragment : OpFunctions prog) (noTemps : s.vars.any (isTempName ·.name) = false)
    (locals : LocalVars L P s.vars) (h : opExpr prog P e = true)
    (avoid : opListUses prog L e = true) (asRef : Bool) :
    CheckReads (checkExprAs prog asRef e) s (ScalarTypedAs prog (Strict s) s.vars e) :=
  checkedFieldArg mode fragment noTemps locals e (opArg_of_expr h) avoid asRef

end MojoGrimoire.Soundness
