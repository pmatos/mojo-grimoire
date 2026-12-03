import MojoGrimoire.Soundness.ScalarOperand

/-!
Short-circuit evaluation on a scalar returns the deciding operand, which
has the type of either side. An operand located in the store can be read
again after its truth test.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- At every budget, dropping the empty schedule is read-only. -/
theorem dropEmptyRead (prog : Program) (fuel : Nat) (env : Env) (m : Machine) :
    ReadOnly (dropAll prog fuel env []) m () := by
  cases fuel with
  | zero => exact ReadOnly.out _ _
  | succ n => exact (ReadOnly.pure _ _).nested 1

/-- Destroying a complete scalar changes nothing and can exhaust the budget. -/
theorem destroyScalar {t v} (h : ScalarValue t v) (prog : Program) (fuel : Nat) (m : Machine) :
    ReadOnly (destroy prog fuel v) m () := by
  cases fuel with
  | zero => exact ReadOnly.out _ _
  | succ n => cases h <;> exact (ReadOnly.pure _ _).nested 3

namespace ScalarLogic

theorem logicValue {prog : Program} {env : Env} {m : Machine} {t v}
    (hv : ScalarValue t v) (fuel : Nat) (isOr : Bool) (rhs : Expr)
    (right : Gives (evalExpr prog fuel env rhs) m (ScalarValue t))
    (r : Option Ref) (read : ∀ ref, r = some ref → ReadOnly (readRef ref) m v) :
    Gives (do
      let decides := (← asTruth v) == isOr
      if decides then
        let w ← match r with
          | some ref => do
            let w ← readRef ref
            dropAll prog fuel env []
            pure w
          | none => do dropAll prog fuel env []; pure v
        dropAll prog fuel env []
        pure w
      else do
        dropAll prog fuel env []
        evalExpr prog fuel env rhs) m (ScalarValue t) := by
  have drop := dropEmptyRead prog fuel env m
  obtain ⟨b, truth⟩ := scalarTruth hv
  rw [truth]
  simp only [pure_bind]
  split
  · have finish : ReadOnly (do
        dropAll prog fuel env []
        dropAll prog fuel env []
        pure v) m v := drop.bind (drop.bind (ReadOnly.pure v m))
    cases r with
    | none => exact ⟨_, hv, finish⟩
    | some ref => exact ⟨_, hv, (read ref rfl).bind finish⟩
  · obtain ⟨w, hw, run⟩ := right
    exact ⟨w, hw, drop.bind run⟩

theorem logicStep {prog : Program} {env : Env} {m : Machine} {a b : Expr} {t : Ty}
    (fuel : Nat) (isOr : Bool) (noCopy : copiedTest prog a = none)
    (left : Gives (evalOperand prog fuel env a) m (OperandAt m t))
    (right : Gives (evalExpr prog fuel env b) m (ScalarValue t)) :
    Gives (logicWith prog (evalOperand prog fuel env) (loadGetter prog fuel env)
        (callFun prog fuel · ·) (destroy prog fuel) (dropAll prog fuel env)
        (evalExpr prog fuel env) isOr a b [] []) m (ScalarValue t) := by
  unfold logicWith
  rw [noCopy]
  apply left.bind
  intro o typed
  cases typed with
  | val type =>
    cases type <;> simp only [pure_bind] <;> first
      | exact logicValue (.int _) fuel isOr b right none (by simp)
      | exact logicValue (.bool _) fuel isOr b right none (by simp)
  | loc slot type =>
    have get := readSlot slot type
    cases type <;>
      refine Gives.bind (q := fun w => w = _) ⟨_, rfl, get⟩ ?_ <;>
      rintro _ rfl <;>
      first
      | exact logicValue (.int _) fuel isOr b right (some _) (by rintro _ ⟨⟩; exact get)
      | exact logicValue (.bool _) fuel isOr b right (some _) (by rintro _ ⟨⟩; exact get)

end ScalarLogic

open ScalarLogic

/-- A scalar short-circuiting operation tests the left operand, then evaluates
the right operand only when the left does not decide the result. -/
theorem evalLogicScalar {prog : Program} {env : Env} {m : Machine} {a b : Expr} {t : Ty}
    (isOr : Bool) (left : ScalarEvaluation prog env m a t)
    (right : ScalarEvaluation prog env m b t) (scalar : t = .int ∨ t = .bool)
    (noCopy : copiedTest prog a = none) (fuel : Nat) :
    Gives (evalLogic prog fuel env isOr a b [] []) m (ScalarValue t) := by
  cases fuel with
  | zero =>
    obtain ⟨w, hw⟩ := scalarInhabited scalar
    exact Gives.out m hw
  | succ n => exact (logicStep n isOr noCopy (left.operand n) (right.value n)).nested 2

end MojoGrimoire.Soundness
