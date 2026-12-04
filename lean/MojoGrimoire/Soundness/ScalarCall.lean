import MojoGrimoire.Soundness.RunMain
import MojoGrimoire.Soundness.ScalarScope

/-!
A statement that calls a function with no arguments. The call evaluates
no arguments, runs the callee's body from no variables with less fuel, and
destroys the value it gives back, `None` or a scalar. When every function is safe to call
with less fuel, the call keeps every cell of the caller, so the caller's
frame holds after it.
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

/-- A discarded call with no arguments of a function with no parameters
gives nothing back and extends the store, when every function is safe to
call with less fuel. -/
theorem evalCall_discard {prog : Program} {f fd env m fuel}
    (noStruct : findStruct prog f = none) (callee : findCallee prog f = some fd)
    (params : fd.params = []) (mem : fd ∈ prog.funs) (calls : SafeCalls prog fuel) :
    Executes (evalCall prog fuel env (.call f []) [] [] [] true) m
      (fun r store => r = .value .none ∧ Extends m.store store) := by
  cases fuel with
  | zero => exact Executes.out _ _
  | succ j =>
    rw [evalCall]
    simp only [noStruct, callee, params, List.isEmpty_nil, ite_true, List.filter_nil]
    apply Executes.nested 1
    apply (evalArgs_nil prog j env m).bind
    rintro _ s0 ⟨rfl, e0⟩
    apply (loadArgs_nil prog j env s0).bind
    rintro _ s1 ⟨rfl, e1⟩
    apply (dropEmptyRead prog j env s1).bindExec
    have start : s1.store = m.store := by rw [e1, e0]
    apply Executes.bind (q := fun r store => (∃ v, r = .value v) ∧ Extends m.store store)
    · apply callFun_of_body (bound := fun env' store => env' = [] ∧ store = m.store)
        (returned := fun r store => Returns fd.result r ∧ Extends m.store store) j
      · rw [params]
        exact Executes.pure ⟨rfl, start⟩
      · rintro n _ s eq ⟨rfl, same⟩
        exact (calls fd mem n (by omega) s).weaken fun _ _ ⟨r, grown⟩ => ⟨r, same ▸ grown⟩
      · rintro n r s3 - ⟨typed, e3⟩
        apply (dropEmptyRead prog j env s3).bindExec
        apply (destroy_returned typed prog j s3).bind
        intro _ s5 e5
        obtain ⟨v, rfl, -⟩ := typed
        exact Executes.pure ⟨⟨v, rfl⟩, by rw [e5]; exact e3⟩
    · rintro r s3 ⟨⟨v, rfl⟩, e3⟩
      apply (dropEmptyRead prog j env s3).bindExec
      exact Executes.pure ⟨rfl, e3⟩

/-- A call statement keeps the variables and extends the store, when every
function is safe to call with less fuel than the statement has. -/
theorem execCall {prog : Program} {f fd refs env m fuel}
    (noStruct : findStruct prog f = none) (callee : findCallee prog f = some fd)
    (params : fd.params = []) (mem : fd ∈ prog.funs) (calls : SafeCalls prog fuel) :
    Executes (execStmt prog fuel refs env (.expr (.call f []))) m
      (fun env' store => env' = env ∧ Extends m.store store) := by
  cases fuel with
  | zero => exact Executes.out _ _
  | succ n =>
    rw [execStmt]
    apply Executes.nested 1
    cases n with
    | zero => exact Executes.out _ _
    | succ k =>
      rw [evalResult]
      apply Executes.bind (Executes.nested 1
        (evalCall_discard noStruct callee params mem (calls.mono (by omega))))
      rintro _ s0 ⟨rfl, e0⟩
      apply (Executes.pure (a := Value.none) (m := s0)
        (post := fun v s => v = .none ∧ s = s0.store) ⟨rfl, rfl⟩).bind
      rintro _ s1 ⟨rfl, e1⟩
      apply (destroy_none prog (k + 1) s1).bind
      intro _ s2 e2
      exact Executes.pure ⟨rfl, e2 ▸ e1 ▸ e0⟩

/-- A call statement keeps the caller's variables and their cells. -/
theorem RunsStmt.call {prog : Program} {res : Ty} {vars : List VarState} {f : Name} {fd : FunDecl}
    (noStruct : findStruct prog f = none) (callee : findCallee prog f = some fd)
    (params : fd.params = []) (mem : fd ∈ prog.funs) :
    RunsStmt prog res vars vars true (.expr (.call f [])) := by
  apply RunsStmt.ofExec
  intro fuel env m calls frame
  apply (execCall (refs := false) (env := env) noStruct callee params mem calls).weaken
  rintro _ store ⟨same, grown⟩
  rw [same]
  have same : ∀ b ∈ env, store[b.2.ref.loc]? = m.store[b.2.ref.loc]? :=
    fun b mem => grown.same _ (frame.allocated mem)
  exact ScopePost.same (frame.keep same) rfl (Confined.ofExtends grown)

end MojoGrimoire.Soundness
