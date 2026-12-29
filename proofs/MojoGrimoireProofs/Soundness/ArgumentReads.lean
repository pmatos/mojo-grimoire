import MojoGrimoireProofs.Soundness.ScalarArgCheck
import MojoGrimoireProofs.Soundness.ViewedLiterals

/-!
Checking an argument that is no place, whatever its expression: when its own
check reads the state, so does its check as an argument, and it has the type
of its parameter. The match of an argument waits for the arguments after it,
is made in the argument's turn, and may be tried again without copies; none
of that changes what a check that succeeds gives. A call of an ordinary
callee, a name that is no internal operation of the model, takes no
argument in its turn and only literals nowhere.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

namespace ScalarCheck

/-- An argument of the fragment that is no place is no text, function,
literal list or transfer either, and carries no drops. -/
theorem opArg_forms {prog : Program} {P : List (Name × Ty)} {b : Expr} (h : opArg prog P b = true) :
    (∀ t, b ≠ .str t) ∧ (∀ f, b ≠ .funRef f) ∧ (∀ t es, b ≠ .list t es) ∧ (∀ p, b ≠ .transfer p) ∧
      (∀ inner pre early post, b ≠ .withDrops inner pre early post) ∧ ∀ x v, b ≠ .temp x v := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> rintro rfl <;> simp [opArg, opExpr] at h

/-- Putting off the errors of a late getter does not change what a check
reads. -/
theorem lateCheckReads {α : Type} {x : CheckM α} {s : Check.State} {P : α → Prop} (prog : Program)
    (rest : Option (CheckError → CheckM Unit)) (typing : CheckM Unit) (e : Expr) (h : CheckReads x s P) :
    CheckReads (lateCheck prog rest typing e x) s P := by
  unfold lateCheck
  split
  · split
    · refine CheckReads.catchAll h fun _ => ?_
      split
      · exact CheckReads.afterAny fun _ _ => CheckReads.fail _
      · exact CheckReads.fail _
    · exact h
  · split
    · refine CheckReads.catchAll h fun _ => ?_
      split
      · exact CheckReads.afterAny fun _ _ => CheckReads.fail _
      · exact CheckReads.fail _
    · exact h
  · exact h

/-- An ordinary callee takes no argument in its turn. -/
theorem argTurn_ordinary {callee : Name} (ordinary : OrdinaryCallee callee) (prog : Program) (prm : Option Param)
    (e : Expr) : argTurn prog callee prm e = .late := by
  simp [argTurn, takenInTurn, ordinary.notSetter, ordinary.notLate prog]

/-- An ordinary callee takes no literal only. -/
theorem literalOnly_ordinary {callee : Name} (ordinary : OrdinaryCallee callee) (prm : Param) :
    literalOnly callee prm = false := by
  simp [literalOnly, stringOp, ordinary.text]

/-- The check of an argument's value reads the state, and gives what its own
check gives. -/
theorem lateArgReads {prog : Program} {s : Check.State} {e : Expr} {Q : Ty → Prop} {callee : Name}
    (ordinary : OrdinaryCallee callee) (rest : Option (CheckError → CheckM Unit)) (typing : CheckM Unit)
    (fit : Fit) (prm : Param) (noView : isView prm.ty = false) {x : CheckM Ty} (fixed : ∀ t, Q t → fixedIn fit t = true)
    (h : ∀ b, CheckReads x {s with standing := b} Q) :
    CheckReads (lateArg prog rest typing callee e fit prm x) s Q := by
  unfold lateArg
  apply lateCheckReads
  have turn : withTurn prog callee prm e x = x := by
    unfold withTurn
    rw [argTurn_ordinary ordinary]
    rfl
  dsimp only
  rw [turn]
  apply CheckReads.bind (CheckReads.asElement callee e h)
  intro t typed
  have static : staticArg callee prm t = pure t := by
    unfold staticArg
    simp only [literalOnly_ordinary ordinary, Bool.false_and, Bool.false_eq_true, ite_false]
  rw [static, pure_bind, viewedAs_plain prog fit noView, pure_bind]
  apply CheckReads.bindGet
  intro _
  split <;> split <;> first
    | exact CheckReads.pure _ typed
    | exact CheckReads.bind (expectSame fit prm.ty t (fixed t typed)) fun _ _ => CheckReads.pure _ typed

/-- Whether a value is checked by reference once is read from the state. -/
theorem copiesRefReads (prog : Program) (e : Expr) (s : Check.State) :
    CheckReads (copiesRef prog e) s (fun _ => True) :=
  CheckReads.bindGet fun _ => CheckReads.pure _ trivial

/-- Matching a value with its parameter's type reads the state, and gives
what the value's check gives of that type. -/
theorem valueArgReads {prog : Program} {s : Check.State} {e : Expr} {Q : Ty → Prop}
    (rest : Option (CheckError → CheckM Unit)) (fit : Fit) (t : Ty) (check : Bool → CheckM Ty) (retry : CheckM Bool)
    (fixed : ∀ u, Q u → fixedIn fit u = true) (value : ∀ ref, CheckReads (check ref) s Q) :
    CheckReads (valueArg prog false rest e fit t check retry) s (fun _ => Q t) := by
  cases rest with
  | none =>
    show CheckReads (do
      if ← copiesRef prog e then
        let u ← check true
        expectArg fit t u
        requireImplicitCopy prog u
      else resultCopyLast e fit t check retry) s _
    apply CheckReads.bind (copiesRefReads prog e s)
    intro b _
    cases b with
    | true =>
      apply CheckReads.bind (value true)
      intro u typed
      apply CheckReads.bind (expectSame fit t u (fixed u typed))
      rintro _ rfl
      exact (CheckReads.ofReadOnly (CallInput.readonly_implicit prog _) s).weaken fun _ _ => typed
    | false => exact resultCopyRetry fit t check retry fixed (value false)
  | some rest =>
    show CheckReads (resultArg prog e fit t check retry rest) s _
    unfold resultArg
    apply CheckReads.bind (copiesRefReads prog e s)
    intro b _
    cases b with
    | true =>
      apply CheckReads.bind (value true)
      intro u typed
      apply CheckReads.bind (CheckReads.deferMatch _ (expectSame fit t u (fixed u typed)))
      rintro _ rfl
      exact (CheckReads.deferMatch _ (CheckReads.ofReadOnly (CallInput.readonly_implicit prog _) s)).weaken
        fun _ _ => typed
    | false =>
      apply CheckReads.bind (CheckReads.rethrow _ (value false))
      intro u typed
      exact (CheckReads.deferMatch _ (expectSame fit t u (fixed u typed))).weaken fun _ same => same ▸ typed

/-- Finding the places that an argument passed by reference is read from reads the state. -/
theorem passedLocsReads (prog : Program) (e : Expr) (os : List Place) (late : Bool) (s : Check.State) :
    CheckReads (passedLocs prog e os late) s (fun _ => True) := by
  unfold passedLocs
  split
  · exact lateLocsReads prog e s
  · exact CheckReads.ofReadOnly (viewedLocs_readonly prog e os) s

/-- An argument that names no function is checked for a parameter as it is. -/
theorem argumentAt_of_ne {prog : Program} {callee : Name} {t : Ty} {e : Expr} {value : CheckM Ty}
    (notFun : ∀ f, e ≠ .funRef f) : argumentAt prog callee t e value = value := by
  unfold argumentAt
  split
  · exact absurd rfl (notFun _)
  · exact valueAt_of_ne notFun

/-- What follows an argument taken as a value, the places it reads late,
reads the state. -/
theorem takenValueReads {prog : Program} {s : Check.State} {e : Expr} {Q : Ty → Prop} {callee : Name}
    (rest : Option (CheckError → CheckM Unit)) (fit : Fit) (t : Ty) (check : Bool → CheckM Ty) (retry : CheckM Bool)
    (notFun : ∀ f, e ≠ .funRef f) (fixed : ∀ u, Q u → fixedIn fit u = true) (value : ∀ ref, CheckReads (check ref) s Q) :
    CheckReads (do
      valueArg prog false rest e fit t (fun r => argumentAt prog callee t e (check r)) retry
      let k ← mark
      if (ArgTurn.late == ArgTurn.built) = true then pure ([], k) else do pure (← lateLocs prog e, k)) s
      (fun _ => Q t) := by
  simp only [argumentAt_of_ne notFun]
  apply CheckReads.bind (valueArgReads rest fit t check retry fixed value)
  intro _ typed
  apply CheckReads.bind (markReads s)
  intro _ _
  exact CheckReads.bind (lateLocsReads prog e s) fun _ _ => CheckReads.pure _ typed

/-- An argument that is no place, text or function, passed to a parameter
that takes a value or borrows one, reads the state, and has its parameter's
type. -/
theorem passExprReads {prog : Program} {s : Check.State} {e : Expr} {Q : Ty → Prop} {callee : Name} {prm : Param}
    (ordinary : OrdinaryCallee callee) (fit : Fit) (check : Bool → CheckM Ty) (transfer typing : CheckM Unit)
    (rest : Option (CheckError → CheckM Unit)) (notStr : ∀ t, e ≠ .str t) (notFun : ∀ f, e ≠ .funRef f)
    (conv : prm.conv = .read ∨ prm.conv = .owned) (noView : isView prm.ty = false) (fixed : ∀ t, Q t → fixedIn fit t = true)
    (value : ∀ b ref, CheckReads (check ref) {s with standing := b} Q) :
    CheckReads (passExprArg prog fit callee prm e check transfer typing rest) s (fun _ => Q prm.ty) := by
  have notMut : (prm.conv == .mutable) = false := by rcases conv with c | c <;> rw [c] <;> rfl
  have notOut : (prm.conv == .out) = false := by rcases conv with c | c <;> rw [c] <;> rfl
  have checked (ref : Bool) :
      CheckReads (lateArg prog rest typing callee e fit prm (check ref)) s Q :=
    lateArgReads ordinary rest typing fit prm noView fixed fun b => value b ref
  obtain ⟨c, x, u⟩ := prm
  dsimp only at conv notMut notOut
  rcases conv with rfl | rfl
  all_goals
    unfold passExprArg
    dsimp only
    split
    · exact absurd rfl (notStr _)
    simp only [notOut, notMut, argTurn_ordinary ordinary, ordinary.maker, Bool.or_false, Bool.false_and, Bool.false_eq_true, ite_false, pure_bind]
    split
    · exact takenValueReads rest fit u _ _ notFun fixed fun _ => checked _
    apply CheckReads.bind (CheckReads.ofReadOnly (locOf_readonly prog e) s)
    intro r _
    split
    · apply CheckReads.bind (checked true)
      intro t typed
      apply CheckReads.bind (CheckReads.deferMatch? _ _ (expectSame fit u t (fixed t typed)))
      rintro _ rfl
      exact CheckReads.bind (passedLocsReads prog e _ _ s) fun _ _ =>
        CheckReads.bind (markReads s) fun _ _ => CheckReads.pure _ typed
    · exact takenValueReads rest fit u _ _ notFun fixed fun _ => checked _

/-- An argument that is no place, text or subscript read late, and that is
located nowhere or cannot be changed there, cannot be passed `mut`. -/
theorem passExprMut {prog : Program} {s : Check.State} {e : Expr} {Q : Ty → Prop} {callee : Name} {prm : Param}
    (ordinary : OrdinaryCallee callee) (fit : Fit) (check : Bool → CheckM Ty) (typing : CheckM Unit)
    (rest : Option (CheckError → CheckM Unit)) (notStr : ∀ t, e ≠ .str t)
    (noGetter : ∀ g args, e = .call g args → lateGetter prog g = false)
    (noDrops : ∀ inner pre early post, e ≠ .withDrops inner pre early post) (noTemp : ∀ x v, e ≠ .temp x v)
    (isMut : prm.conv = .mutable) (noView : isView prm.ty = false)
    (located : CheckReads (locOf prog e) s (fun r => r = none ∨ r = some ([], false)))
    (fixed : ∀ t, Q t → fixedIn fit t = true)
    (value : ∀ b ref, CheckReads (check ref) {s with standing := b} Q) :
    CheckReads (passExprArg prog fit callee prm e check (pure ()) typing rest) s (fun _ => False) := by
  have notStored : storedGetter prog e = false := by
    unfold storedGetter
    cases e <;> first
      | rfl
      | exact absurd rfl (noDrops _ _ _ _)
      | exact absurd rfl (noTemp _ _)
      | simp [calleeOf?, noGetter _ _ rfl]
  have noneLate (x : CheckM Ty) : lateMutArg prog fit prm.ty e x rest = pure none := by
    unfold lateMutArg
    split
    · rename_i eq
      split at eq
      · cases eq
        simp only [noGetter _ _ rfl, Bool.false_eq_true, ite_false]
      · exact absurd rfl (noDrops _ _ _ _)
      · cases eq
    · rfl
  obtain ⟨c, x, u⟩ := prm
  dsimp only at isMut
  subst isMut
  unfold passExprArg
  dsimp only at noneLate ⊢
  split
  · exact absurd rfl (notStr _)
  simp only [argTurn_ordinary ordinary, Check.passedByValue_mutable prog (prm := ⟨.mutable, x, u⟩) rfl, notStored, noneLate,
    Bool.false_and, Bool.false_eq_true, ite_false, pure_bind]
  apply CheckReads.bind located
  rintro _ (rfl | rfl)
  · exact CheckReads.bind (CheckReads.deferMatch? _ _ (CheckReads.fail (post := fun _ => False) _)) fun _ f => f.elim
  · apply CheckReads.bind (lateArgReads ordinary rest typing fit ⟨.mutable, x, u⟩ noView fixed fun b => value b true)
    intro _ _
    exact CheckReads.bind (CheckReads.deferMatch? _ _ (CheckReads.fail (post := fun _ => False) _)) fun _ f => f.elim

end ScalarCheck

end MojoGrimoire.Soundness
