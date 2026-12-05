import MojoGrimoire.Soundness.ScalarCallValue
import MojoGrimoire.Soundness.ScalarScope

/-!
A statement that calls a function with scalar arguments and destroys the
value it gives back, `None` or a scalar. When every function is safe to
call with less fuel, the call keeps every cell of the caller but those
of variables passed `mut`, which hold scalars of the same types, so the
caller's frame holds after it.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- A call statement keeps the variables and overwrites only scalars in
cells of the caller's variables, with scalars of the same types, when
every function is safe to call with less fuel than the statement has. -/
theorem execCall {prog : Program} {vars f fd refs env m fuel} {args : List Expr}
    (callee : ScalarCallee prog f fd) (argsRun : ArgsRun prog vars env fd args)
    (calls : SafeCalls prog fuel) (frame : ScalarFrame m.store vars env) :
    Executes (execStmt prog fuel refs env (.expr (.call f args))) m
      (fun env' store => env' = env ∧ Overwrites env m.store store) := by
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
        (evalCall_returns true callee argsRun (calls.mono (by omega)) frame))
      rintro _ s0 ⟨none, -, call⟩
      have e0 := Overwrites.call call
      rw [none rfl]
      apply (Executes.pure (a := Value.none) (m := s0)
        (post := fun v s => v = .none ∧ s = s0.store) ⟨rfl, rfl⟩).bind
      rintro _ s1 ⟨rfl, e1⟩
      apply (destroy_none prog (k + 1) s1).bind
      intro _ s2 e2
      exact Executes.pure ⟨rfl, e2 ▸ e1 ▸ e0⟩

/-- A call statement keeps the caller's variables, and the types of their cells. -/
theorem RunsStmt.call {prog : Program} {res : Ty} {vars : List VarState} {f : Name} {args : List Expr}
    {t : Ty} (typed : ScalarTyped prog vars (.call f args) t) :
    RunsStmt prog res vars vars true (.expr (.call f args)) := by
  apply RunsStmt.ofExec
  intro fuel env m calls frame
  cases typed with
  | call callee _ _ _ _ arity typedArgs places exclusive =>
  have argsRun : ArgsRun prog vars env _ args := ⟨arity, fun a mem => by
      obtain ⟨prm, hp⟩ := exists_zip_of_mem_left arity mem
      exact (typedArgs a prm hp).scalarExpr,
    typedArgs, fun a prm hp => evalScalarTyped (typedArgs a prm hp), places, exclusive⟩
  apply (execCall (refs := false) callee argsRun calls frame).weaken
  rintro _ store ⟨same, grown⟩
  rw [same]
  exact ScopePost.same (frame.overwrite grown) rfl (Confined.ofOverwrites grown)

end MojoGrimoire.Soundness
