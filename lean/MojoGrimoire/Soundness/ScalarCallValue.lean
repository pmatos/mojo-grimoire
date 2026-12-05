import MojoGrimoire.Soundness.RunMain
import MojoGrimoire.Soundness.ScalarLogic

/-!
A call with no arguments, of a function with no parameters, evaluates no
argument, runs the body of the function from no variables with less fuel,
and gives back what the body returns: a value of the function's result
type, or nothing when the call is a statement, which destroys the value.
When every function is safe to call with less fuel, the call keeps every
cell of the store. The same call is a value, an operand and a result of
an expression.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- Evaluating no arguments for no parameters changes nothing. -/
theorem evalArgs_nil (prog : Program) (fuel : Nat) (env : Env) (m : Machine) :
    Executes (evalArgs prog fuel env [] []) m (fun ps store => ps = [] ∧ store = m.store) := by
  cases fuel with
  | zero => exact Executes.out _ _
  | succ n => exact (Executes.pure ⟨rfl, rfl⟩).nested 1

/-- Reading no pending arguments changes nothing. -/
theorem loadArgs_nil (prog : Program) (fuel : Nat) (env : Env) (m : Machine) :
    Executes (loadArgs prog fuel env []) m (fun as store => as = [] ∧ store = m.store) := by
  cases fuel with
  | zero => exact Executes.out _ _
  | succ n => exact (Executes.pure ⟨rfl, rfl⟩).nested 1

/-- Destroying `None` changes nothing. -/
theorem destroy_none (prog : Program) (fuel : Nat) (m : Machine) :
    Executes (destroy prog fuel .none) m (fun _ store => store = m.store) := by
  cases fuel with
  | zero => exact Executes.out _ _
  | succ n =>
    rw [destroy.eq_def]
    change Executes (nested 3 (pure ())) m _
    exact Executes.nested 3 (Executes.pure (a := ()) rfl)

/-- Destroying a value that a function returns changes nothing. -/
theorem destroy_returned {t : Ty} {r : Result} (typed : Returns t r) (prog : Program) (fuel : Nat)
    (m : Machine) : Executes (destroy prog fuel r.owned) m (fun _ store => store = m.store) := by
  obtain ⟨v, rfl, none | scalar⟩ := typed
  · rw [none.1]
    exact destroy_none prog fuel m
  · exact (destroyScalar scalar prog fuel m).executes.weaken fun _ _ h => h.2

/-- A call with no arguments of a function with no parameters extends the
store, when every function is safe to call with less fuel. It gives back
a value of the function's result type, or nothing when it is discarded,
once it destroys that value. -/
theorem evalCall_returns {prog : Program} {f fd env m fuel} (discard : Bool)
    (callee : ScalarCallee prog f fd) (calls : SafeCalls prog fuel) :
    Executes (evalCall prog fuel env (.call f []) [] [] [] discard) m (fun r store =>
      (discard = true → r = .value .none) ∧ (discard = false → Returns fd.result r) ∧
        Extends m.store store) := by
  cases fuel with
  | zero => exact Executes.out _ _
  | succ j =>
    rw [evalCall]
    simp only [callee.noStruct, callee.found, callee.params, List.isEmpty_nil, ite_true,
      List.filter_nil]
    apply Executes.nested 1
    apply (evalArgs_nil prog j env m).bind
    rintro _ s0 ⟨rfl, e0⟩
    apply (loadArgs_nil prog j env s0).bind
    rintro _ s1 ⟨rfl, e1⟩
    apply (dropEmptyRead prog j env s1).bindExec
    have start : s1.store = m.store := by rw [e1, e0]
    apply Executes.bind (q := fun r store => Returns fd.result r ∧ Extends m.store store)
    · apply callFun_of_body (bound := fun env' store => env' = [] ∧ store = m.store)
        (returned := fun r store => Returns fd.result r ∧ Extends m.store store) j
      · rw [callee.params]
        exact Executes.pure ⟨rfl, start⟩
      · rintro n _ s eq ⟨rfl, same⟩
        exact (calls fd callee.mem n (by omega) s).weaken fun _ _ ⟨r, grown⟩ => ⟨r, same ▸ grown⟩
      · rintro n r s3 - ⟨typed, e3⟩
        apply (dropEmptyRead prog j env s3).bindExec
        cases discard
        · exact Executes.pure ⟨typed, e3⟩
        · apply (destroy_returned typed prog j s3).bind
          intro _ s5 e5
          exact Executes.pure ⟨typed, by rw [e5]; exact e3⟩
    · rintro r s3 ⟨typed, e3⟩
      apply (dropEmptyRead prog j env s3).bindExec
      obtain ⟨v, rfl, hv⟩ := typed
      cases discard
      · exact Executes.pure ⟨nofun, fun _ => ⟨v, rfl, hv⟩, e3⟩
      · exact Executes.pure ⟨fun _ => rfl, nofun, e3⟩

/-- A call with no arguments gives back a value of its function's result
type and extends the store. -/
theorem evalResult_call {prog : Program} {f fd env m fuel} (callee : ScalarCallee prog f fd)
    (calls : SafeCalls prog fuel) :
    Executes (evalResult prog fuel env (.call f [])) m
      (fun r store => Returns fd.result r ∧ Extends m.store store) := by
  cases fuel with
  | zero => exact Executes.out _ _
  | succ n =>
    rw [evalResult]
    exact ((evalCall_returns false callee (calls.mono (Nat.le_succ n))).weaken
      fun _ _ ⟨_, typed, grown⟩ => ⟨typed rfl, grown⟩).nested 1

/-- The value, operand and result of a call with no arguments: a value of
its function's result type, in a store that extends the one it starts
from. -/
theorem ScalarEvaluation.call {prog : Program} {f fd env m fuel} (callee : ScalarCallee prog f fd)
    (calls : SafeCalls prog fuel) : ScalarEvaluation prog fuel env m (.call f []) fd.result := by
  refine ⟨?_, ?_, evalResult_call callee calls⟩
  · cases fuel with
    | zero => exact Executes.out _ _
    | succ n =>
      change Executes (nested 1 (do (← evalResult prog n env (.call f [])).read)) m _
      apply Executes.nested 1
      apply (evalResult_call callee (calls.mono (Nat.le_succ n))).bind
      rintro _ s ⟨⟨v, rfl, typed⟩, grown⟩
      exact Executes.pure ⟨typed, grown⟩
  · cases fuel with
    | zero => exact Executes.out _ _
    | succ n =>
      have late : Interp.lateCall prog (.call f []) = none := by
        simp [Interp.lateCall, callee.notLate]
      unfold evalOperand
      dsimp only
      rw [late]
      apply Executes.nested 1
      apply (evalResult_call callee (calls.mono (Nat.le_succ n))).bind
      rintro _ s ⟨⟨v, rfl, typed⟩, grown⟩
      exact Executes.pure ⟨.val typed, grown⟩

end MojoGrimoire.Soundness
