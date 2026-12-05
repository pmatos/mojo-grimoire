import MojoGrimoire.Soundness.ScalarCallValue
import MojoGrimoire.Soundness.ScalarScope

/-!
A statement that calls a function with no arguments and destroys the
value it gives back, `None` or a scalar. When every function is safe to
call with less fuel, the call keeps every cell of the caller, so the
caller's frame holds after it.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- A call statement keeps the variables and extends the store, when every
function is safe to call with less fuel than the statement has. -/
theorem execCall {prog : Program} {f fd refs env m fuel} (callee : ScalarCallee prog f fd)
    (calls : SafeCalls prog fuel) :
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
        (evalCall_returns true callee (calls.mono (by omega))))
      rintro _ s0 ⟨none, -, e0⟩
      rw [none rfl]
      apply (Executes.pure (a := Value.none) (m := s0)
        (post := fun v s => v = .none ∧ s = s0.store) ⟨rfl, rfl⟩).bind
      rintro _ s1 ⟨rfl, e1⟩
      apply (destroy_none prog (k + 1) s1).bind
      intro _ s2 e2
      exact Executes.pure ⟨rfl, e2 ▸ e1 ▸ e0⟩

/-- A call statement keeps the caller's variables and their cells. -/
theorem RunsStmt.call {prog : Program} {res : Ty} {vars : List VarState} {f : Name} {fd : FunDecl}
    (callee : ScalarCallee prog f fd) :
    RunsStmt prog res vars vars true (.expr (.call f [])) := by
  apply RunsStmt.ofExec
  intro fuel env m calls frame
  apply (execCall (refs := false) (env := env) callee calls).weaken
  rintro _ store ⟨same, grown⟩
  rw [same]
  have same : ∀ b ∈ env, store[b.2.ref.loc]? = m.store[b.2.ref.loc]? :=
    fun b mem => grown.same _ (frame.allocated mem)
  exact ScopePost.same (frame.keep same) rfl (Confined.ofExtends grown)

end MojoGrimoire.Soundness
