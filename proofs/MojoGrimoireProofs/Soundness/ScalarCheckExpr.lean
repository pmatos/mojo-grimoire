import MojoGrimoireProofs.Check.OperatorNames
import MojoGrimoireProofs.Soundness.FilledNames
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

/-- The parameter that the right operand is an argument for, beside a left
operand that is a value, is a scalar read by the operator's method. -/
theorem scalarRightParam {prog : Program} {P : List (Name × Ty)} {op : BinOp} {a b : Expr} {t : Ty} {fit : Fit}
    {prm : Param} (hb : opArg prog P b = true) (ha : opArg prog P a = true)
    (some : rightParam op a b t = some (fit, prm)) : ArgParam prog prm ∧ prm.conv = .read ∧ prm.ty = .int := by
  have literal : literalTy b = none := by cases b <;> first | rfl | simp [opArg, opExpr] at hb
  unfold rightParam at some
  split at some
  · next u left =>
    cases some
    simp only [leftLiteral, literalNumTy?, Option.filter_eq_some_iff] at left
    have int : u = .int := by
      obtain ⟨left, -⟩ := left
      split at left
      · exact (Option.some.inj left).symm
      · split at left
        · simp [opArg, opExpr] at ha
        · cases left
    subst int
    exact ⟨ArgParam.scalar rfl, rfl, rfl⟩
  · rw [literal] at some
    simp at some

/-- An operand whose calls are ordinary has no getter that waits, so its
check is its own. -/
theorem scalarLateCheck {α : Type} {prog : Program} {P : List (Name × Ty)} {a : Expr} (ha : opExpr prog P a = true)
    (rest : Option (CheckError → CheckM Unit)) (typing : CheckM Unit) (x : CheckM α) :
    lateCheck prog rest typing a x = x := by
  unfold lateCheck
  split
  · rw [lateGetter_free (opExpr_free ha)]; rfl
  · simp [opExpr] at ha
  · rfl

theorem sameScalar (prog : Program) (op : BinOp) (a b : Expr) {t : Ty}
    (value : ValueTy t) : sameTest prog op a b t = false := by
  rcases value with rfl | rfl | rfl <;> simp [sameTest]

theorem requireCopyReads (prog : Program) (s : Check.State) (t : Ty) :
    CheckReads (requireImplicitCopy prog t) s (fun _ => True) := by
  unfold requireImplicitCopy
  apply CheckReads.bindGet
  intro _
  repeat' first
    | exact fail _
    | exact CheckReads.pure _ trivial
    | (apply CheckReads.afterAny; intro _ _)
    | split

end ScalarCheck

open ScalarCheck

/-- The selected right-operand path preserves the frame whenever its operand
check does. Both source logical operators and arithmetic use this fact. In
the ownership phase, a literal on the left of `and` or `or` that decides the
result leaves the right operand unread. -/
theorem ScalarCheck.binaryOperandReads {prog : Program} {P : List (Name × Ty)} {s : Check.State}
    {op : BinOp} {a b : Expr} (fragment : OpFunctions prog) (ha : opExpr prog P a = true)
    (hb : opExpr prog P b = true)
    (va : ∀ ref, CheckReads (checkExprAs prog ref a) s (ScalarTypedAs prog (Strict s) s.vars a))
    (vb : ∀ k ref, CheckReads (checkExprAs prog ref b) (booked s k) (ScalarTypedAs prog (Strict s) s.vars b))
    (ownA ownB : Bool → CheckM Unit) (right : CheckM Ty → CheckM Ty) (delayed : Bool) (method : OrdinaryCallee (binaryMethod op))
    (wrap : ∀ {x : CheckM Ty} {P}, CheckReads x s P → CheckReads (right x) s P) :
    CheckReads (checkBinary prog op a b (typeArg prog a) (typeArg prog b) (checkExprAs prog · a delayed)
      (checkExprAs prog · b delayed) ownA ownB (fun fit prm => do let _ ← checkArg prog fit (binaryMethod op) prm .operand b)
      right) s (ScalarTypedAs prog (Strict s) s.vars (.binary op a b)) := by
  have nca := opExpr_notConstruct ha
  have fa := opArg_of_expr ha
  have fb := opArg_of_expr hb
  have vb' (ref : Bool) : CheckReads (checkExprAs prog ref b) s (ScalarTypedAs prog (Strict s) s.vars b) :=
    vb ⟨s.slotted, s.slotFrom, s.standing, s.owed⟩ ref
  have noList (t es) : b ≠ .list t es := fun eq => by subst eq; simp [opExpr] at hb
  unfold checkBinary
  rw [scalarHeldLeft fa fb]
  simp only [pure_bind, scalarExprModes fa _ delayed none false, scalarExprModes fb _ delayed none false,
    scalarLateCheck ha]
  apply CheckReads.typedFirst
  apply CheckReads.bind (scalarLeftLacks fa s op)
  intro left _
  apply CheckReads.bind (CheckReads.rejectMisfit _ _ _)
  intro _ _
  apply CheckReads.bind (scalarOperandMisfit fa fb s op)
  intro misfit _
  rw [scalarBoolLhsMisfit fa, pure_bind, scalarBoolRhsMisfit fb, pure_bind]
  apply CheckReads.bind (CheckReads.rejectMisfit _ _ _)
  intro _ _
  simp only [rightParamOf, scalarKeepsBefore fa fb, pure_bind, Bool.false_eq_true, ↓reduceIte]
  apply CheckReads.bindGet
  intro c1
  apply CheckReads.bind (scalarReadsSelf fa s op)
  intro self _
  apply CheckReads.bind (P := fun _ => True) (by
    repeat' first
      | exact scalarByRef fa fb s op _
      | exact CheckReads.pure s trivial
      | split)
  intro refA _
  apply CheckReads.bind (va _)
  intro ta typed
  apply CheckReads.bindGet
  intro c2
  have value := typed.valueTy nca
  obtain ⟨copy, hcopy⟩ := scalarCopiedValue fragment fa
  have cases3 : (∀ t, ta ≠ .list t) := by rcases value with h | h | h <;> rw [h] <;> intro _ e <;> cases e
  simp only [sameScalar prog op a b value, copiedLate, Bool.false_and, Bool.false_or, hcopy, pure_bind]
  simp only [Bool.and_false, Bool.false_and, Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte, Bool.or_false,
    leftConvention, scalarReturnsRef fragment fb, pure_bind, bind_pure, bind_assoc]
  have last (t : Ty) (dt : ScalarTypedAs prog (Strict s) s.vars b t) (ka : Nat) :
      CheckReads (do checkedBinaryTy prog op a b ta t ka (← mark)) s
        (ScalarTypedAs prog (Strict s) s.vars (.binary op a b)) :=
    CheckReads.bind (markReads s) fun _ _ => scalarCheckedBinary _ _ ha hb typed dt
  split
  case' isTrue => split
  case' isTrue.isTrue =>
    apply CheckReads.bind (requireCopyReads prog s ta)
    intro _ _
  all_goals
    apply CheckReads.bind (leftTestReads fa value false _ _)
    intro _ _
    split
    · next short =>
      exact wrap (CheckReads.pure s (.short typed nca (Bool.and_eq_true_iff.mp short).2 (opArg_fills fb)))
    · apply CheckReads.bind (markReads s)
      intro ka _
      apply wrap
      split
      · next fit prm chosen =>
        obtain ⟨param, read, int⟩ := scalarRightParam fb fa chosen
        apply CheckReads.bind (scalarArgument fragment fb (fun m => by rw [read] at m; cases m) param
          (fun _ _ => .inl fun u eq => by rw [int] at eq; cases eq) fit method .operand
          (fun m => by rw [read] at m; cases m) vb none (.inr (opExpr_notConstruct hb)))
        rintro _ ⟨dt, -, -⟩
        exact last _ dt ka
      · apply CheckReads.bind (scalarByRef fb fa s op true)
        intro r _
        apply CheckReads.bind (CheckReads.catchAll (vb' r) fun err => by
          repeat' first
            | exact fail _
            | (apply CheckReads.afterAny; intro _ _)
            | split)
        intro tb dt
        exact last _ dt ka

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
theorem scalarBinaryReads {prog : Program} {P : List (Name × Ty)} {s : Check.State} {op : BinOp}
    {a b : Expr} (asRef : Bool) (fragment : OpFunctions prog) (noTemps : s.vars.any (isTempName ·.name) = false)
    (ha : opExpr prog P a = true) (hb : opExpr prog P b = true)
    (va : ∀ k ref, CheckReads (checkExprAs prog ref a) (booked s k) (ScalarTypedAs prog (Strict s) s.vars a))
    (vb : ∀ k ref, CheckReads (checkExprAs prog ref b) (booked s k) (ScalarTypedAs prog (Strict s) s.vars b)) :
    CheckReads (checkExprAs prog asRef (.binary op a b)) s (ScalarTypedAs prog (Strict s) s.vars (.binary op a b)) := by
  rw [checkExprAs, checkBinaryTemps]
  dsimp only
  split
  · exact CheckReads.slotted false (binaryOperandReads (s := {s with slotted := false}) fragment ha hb
      (va ⟨false, s.slotFrom, s.standing, s.owed⟩) (fun k ref => vb k ref) _ _ _ false (binaryMethod_ordinary op)
      (sourceLogicTemps (opArg_of_expr hb) noTemps))
  · apply CheckReads.operation (binaryOperandReads
      (s := {s with slotted := true, slotFrom := s.deferred.size, owed := false}) fragment ha hb (va ⟨true, s.deferred.size, s.standing, false⟩)
      (fun k ref => vb k ref) _ _ _ true (binaryMethod_ordinary op) id)
    intro t typed
    have still (e : Expr) (mem : e ∈ [a, b]) := (actualStill (P := P) (a := e) (.inl (by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact opArg_of_expr ha
      · rw [List.mem_singleton.mp mem]; exact opArg_of_expr hb))).2
    unfold settleOperands
    simp only [bind_assoc]
    apply CheckReads.bind (CheckReads.rejectOwed _)
    intro _ _
    apply CheckReads.bind (settleStill still _ (Nat.le_refl _))
    intro _ _
    apply CheckReads.bind (claimReads prog (Nat.le_refl _))
    intro _ _
    have clean : gettersHaveCleanup prog [a,b] = false :=
      scalarGettersCleanup prog (P := P) (params := []) (by simp [opActuals_nil, opArgs, opArg_of_expr ha, opArg_of_expr hb])
    simp only [finishGetterLoads, clean, Bool.false_eq_true, ↓reduceIte, pure_bind]
    exact CheckReads.pure _ typed

/-- In either phase, reachable or not, the checker derives an argument of
the fragment at its returned type and preserves the whole frame. The
derivation initializes its variables where the checker validates
ownership. This holds in both reference modes, at every stage and
irrespective of which implicit copies it checks. -/
theorem checkedFieldArg {prog : Program} {s : Check.State} {L R : List Name} {P : List (Name × Ty)}
    (mode : ScalarMode s) (fragment : OpFunctions prog) (noTemps : s.vars.any (isTempName ·.name) = false)
    (locals : LocalVars L R P s.vars) : ∀ (e : Expr), opArg prog P e = true → opListUses prog L R e = true →
      ∀ asRef, CheckReads (checkExprAs prog asRef e) s (ScalarTypedAs prog (Strict s) s.vars e) := by
  suffices bounded : ∀ n (s : Check.State), ScalarMode s → s.vars.any (isTempName ·.name) = false →
      LocalVars L R P s.vars → ∀ (e : Expr), sizeOf e < n → opArg prog P e = true → opListUses prog L R e = true →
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
      | var y =>
        exact variableUse mode locals (opListUses_var avoid) (by simpa [opArg, opExpr] using h) asRef
      | field q g =>
        exact fieldUse (Strict s) locals.readOnlyRoot.readable (by simpa [opArg, opExpr] using h) asRef false none false
      | index q i =>
        cases q with
        | var x =>
          simp only [opArg, opExpr, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
          simp only [opListUses, Bool.and_eq_true, List.contains_iff_mem] at avoid
          simp only [Expr.place.sizeOf_spec, Place.index.sizeOf_spec] at lt
          apply checkedListElement mode locals avoid.1 h.1
          · intro t es eq; subst i; simp [opExpr] at h
          · intro str eq; subst i; simp [opExpr] at h
          · exact opExpr_notConstruct h.2
          · exact fun k => ih (booked s k) ⟨mode.phase, mode.quiet⟩ noTemps locals i (by omega)
              (opArg_of_expr h.2) avoid.2
        | _ => simp [opArg, opExpr, fieldRead] at h
      | transferred q => simp [opArg, opExpr, fieldRead] at h
      | deref q => simp [opArg, opExpr, fieldRead] at h
    · simp only [Expr.call.sizeOf_spec] at lt
      exact checkedCallOperand mode fragment locals h avoid
        (fun a mem field ha k => ih (booked s k) ⟨mode.phase, mode.quiet⟩ noTemps locals a
          (by have := List.sizeOf_lt_of_mem mem; omega) field ha)
        (fun a mem field ha q i eq k => by
          subst eq
          have less := List.sizeOf_lt_of_mem mem
          cases q with
          | var x =>
            simp only [opArg, opExpr, Bool.and_eq_true, Option.isNone_iff_eq_none] at field
            simp only [opListUses, Bool.and_eq_true, List.contains_iff_mem] at ha
            simp only [Expr.place.sizeOf_spec, Place.index.sizeOf_spec] at less
            exact plainElement (s := booked s k) ⟨mode.phase, mode.quiet⟩ locals ha.1 field.1
              (fun t es eq => by subst i; simp [opExpr] at field) (fun str eq => by subst i; simp [opExpr] at field)
              (opExpr_notConstruct field.2)
              (fun k => ih (booked s k) ⟨mode.phase, mode.quiet⟩ noTemps locals i (by omega) (opArg_of_expr field.2) ha.2)
          | _ => simp [opArg, opExpr, fieldRead] at field)
        asRef false none false
    · simp only [Expr.unary.sizeOf_spec] at lt
      have plain : noCast op = true := by
        simp only [opArg, opExpr, Bool.and_eq_true] at h
        exact h.1
      exact scalarUnaryReads asRef plain ha (ih {s with slotted := false} ⟨mode.phase, mode.quiet⟩ noTemps locals a (by omega) (opArg_of_expr ha)
        (by simpa [opListUses] using avoid) _)
    · simp only [Expr.binary.sizeOf_spec] at lt
      obtain ⟨va, vb⟩ := Bool.and_eq_true_iff.mp (by simpa [opListUses] using avoid)
      exact scalarBinaryReads asRef fragment noTemps ha hb
        (fun k => ih (booked s k) ⟨mode.phase, mode.quiet⟩ noTemps locals a (by omega) (opArg_of_expr ha) va)
        (fun k => ih (booked s k) ⟨mode.phase, mode.quiet⟩ noTemps locals b (by omega) (opArg_of_expr hb) vb)

/-- In either phase, reachable or not, the checker derives an expression
of the fragment at its returned type and preserves the whole frame. -/
theorem checkedScalarExpr {prog : Program} {s : Check.State} {e : Expr} {L R : List Name} {P : List (Name × Ty)}
    (mode : ScalarMode s) (fragment : OpFunctions prog) (noTemps : s.vars.any (isTempName ·.name) = false)
    (locals : LocalVars L R P s.vars) (h : opExpr prog P e = true)
    (avoid : opListUses prog L R e = true) (asRef : Bool) :
    CheckReads (checkExprAs prog asRef e) s (ScalarTypedAs prog (Strict s) s.vars e) :=
  checkedFieldArg mode fragment noTemps locals e (opArg_of_expr h) avoid asRef

end MojoGrimoire.Soundness
