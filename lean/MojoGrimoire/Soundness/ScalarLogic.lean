import MojoGrimoire.Soundness.ScalarOperand

/-!
Short-circuit evaluation on a scalar returns the deciding operand, which
has the type of either side. An operand located in the store can be read
again after its truth test. The right operand runs from the store that the
left one leaves, and either may call a function, which overwrites it.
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
    (right : Executes (evalExpr prog fuel env rhs) m (fun w store => ValueOf t w ∧ Overwrites env m.store store))
    (r : Option Ref) (read : ∀ ref, r = some ref → ReadOnly (readRef ref) m v) :
    Executes (do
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
        evalExpr prog fuel env rhs) m (fun w store => ValueOf t w ∧ Overwrites env m.store store) := by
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
    | none => exact Gives.exec ⟨_, hv.valueOf, finish⟩
    | some ref => exact Gives.exec ⟨_, hv.valueOf, (read ref rfl).bind finish⟩
  · exact drop.bindExec right

theorem logicStep {prog : Program} {env : Env} {m : Machine} {a b : Expr} {t : Ty}
    (fuel : Nat) (isOr : Bool) (noCopy : copiedTest prog a = none) (scalar : t = .int ∨ t = .bool)
    (left : Executes (evalOperand prog fuel env a) m
      (fun o store => OperandAt store t o ∧ Overwrites env m.store store))
    (right : ∀ state : Machine, Overwrites env m.store state.store →
      Executes (evalExpr prog fuel env b) state
        (fun w store => ValueOf t w ∧ Overwrites env state.store store)) :
    Executes (logicWith prog (evalOperand prog fuel env) (loadGetter prog fuel env)
        (callFun prog fuel · ·) (destroy prog fuel) (dropAll prog fuel env)
        (evalExpr prog fuel env) isOr a b [] []) m
      (fun w store => ValueOf t w ∧ Overwrites env m.store store) := by
  unfold logicWith
  rw [noCopy]
  apply left.bind
  rintro o state ⟨typed, grown⟩
  have later := right state grown
  have widen : ∀ w store, ValueOf t w ∧ Overwrites env state.store store →
      ValueOf t w ∧ Overwrites env m.store store := fun _ _ ⟨hw, more⟩ => ⟨hw, grown.trans more⟩
  cases typed with
  | val type =>
    cases type.scalar scalar <;> simp only [pure_bind] <;> first
      | exact (logicValue (.int _) fuel isOr b later none (by simp)).weaken widen
      | exact (logicValue (.bool _) fuel isOr b later none (by simp)).weaken widen
  | loc slot type =>
    have get := readRoot (m := state) slot type
    cases type <;> refine get.bindExec ?_ <;> first
      | exact (logicValue (.int _) fuel isOr b later (some _) (by rintro _ ⟨⟩; exact get)).weaken widen
      | exact (logicValue (.bool _) fuel isOr b later (some _) (by rintro _ ⟨⟩; exact get)).weaken widen

end ScalarLogic
open ScalarLogic

/-- A scalar short-circuiting operation tests the left operand, then evaluates
the right operand only when the left does not decide the result. -/
theorem evalLogicScalar {prog : Program} {env : Env} {m : Machine} {a b : Expr} {t : Ty}
    (isOr : Bool) (scalar : t = .int ∨ t = .bool) (noCopy : copiedTest prog a = none) (fuel : Nat)
    (left : ∀ n, fuel = n + 1 → Executes (evalOperand prog n env a) m
      (fun o store => OperandAt store t o ∧ Overwrites env m.store store))
    (right : ∀ n, fuel = n + 1 → ∀ state : Machine, Overwrites env m.store state.store →
      Executes (evalExpr prog n env b) state (fun w store => ValueOf t w ∧ Overwrites env state.store store)) :
    Executes (evalLogic prog fuel env isOr a b [] []) m
      (fun w store => ValueOf t w ∧ Overwrites env m.store store) := by
  cases fuel with
  | zero => exact Executes.out _ _
  | succ n => exact (logicStep n isOr noCopy scalar (left n rfl) (right n rfl)).nested 2

end MojoGrimoire.Soundness
