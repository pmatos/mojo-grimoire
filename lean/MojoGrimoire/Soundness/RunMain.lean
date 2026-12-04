import MojoGrimoire.Soundness.Execution
import MojoGrimoire.Soundness.CheckMain

/-!
The scalar body proof runs the real block and checks its remaining locals
at function exit. The enclosing function call can only add budget checks.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

namespace MainCall

/-- The state after an interpreter exception enters its handler. -/
theorem runCatch {α : Type} (x : EvalM α) (handler : Signal → EvalM α) (m : Machine) :
    (tryCatch x handler).run m =
      match x.run m with
      | (.ok a, s) => (.ok a, s)
      | (.error e, s) => (handler e).run s := by
  cases h : x.run m with
  | mk r s =>
    change x m = (r,s) at h
    change ExceptT.tryCatch x handler m = _
    cases r <;> simp only [ExceptT.tryCatch, ExceptT.mk, bind, StateT.bind, h] <;> rfl

/-- Successful execution of a function body falls through into cleanup
of the locals; an exhausted execution reports the resource error. -/
theorem runScalarBody {prog : Program} {body : List Stmt} {m : Machine}
    {post : Env → Array Value → Prop}
    (block : ∀ n, Executes (execBlock prog n false [] body) m post)
    (cleanup : ∀ n env (s : Machine), post env s.store →
      Executes (destroyOwned prog n env) s (fun _ _ => True)) (fuel : Nat) :
    Executes (runBody prog fuel false [] body) m (fun _ _ => True) := by
  cases fuel with
  | zero => exact Executes.out _ _
  | succ n =>
    have inner : Executes (do
        let env ← execBlock prog n false [] body
        destroyOwned prog n env
        pure (Result.value .none)) m (fun _ _ => True) :=
      (block n).bind fun env s ok => (cleanup n env s ok).bind fun _ _ _ =>
        Executes.pure True.intro
    have guarded := inner.nested 1
    intro d
    have actual := guarded d
    generalize h : (nested 1 (do
      let env ← execBlock prog n false [] body
      destroyOwned prog n env
      pure (Result.value .none))).run {m with depth := d} = r at actual
    obtain ⟨signal, after⟩ := r
    rw [runBody, runReadBind]
    change ExecResult d (fun _ _ => True) ((tryCatch _ _ : EvalM Result).run {m with depth := d})
    rw [runCatch, h]
    cases signal with
    | ok => exact actual
    | error e => cases e with
      | returned => exact actual.elim
      | error => exact actual

end MainCall

/-- A parameterless main whose block and final cleanup are safe runs to an allowed
outcome at every fuel and every call-stack depth. -/
theorem runMain_of_block {prog : Program} {body : List Stmt}
    (funs : prog.funs = [mainDecl body]) {post : Env → Array Value → Prop}
    (block : ∀ n, Executes (execBlock prog n false [] body) ⟨#[], #[], 0⟩ post)
    (cleanup : ∀ n env (s : Machine), post env s.store →
      Executes (destroyOwned prog n env) s (fun _ _ => True)) (fuel depth : Nat) :
    Allowed (runMain prog fuel depth) := by
  have found : findFun prog "main" = some (mainDecl body) := by simp [findFun, funs, mainDecl]
  have calls : Executes (callFun prog fuel (mainDecl body) []) ⟨#[], #[], 0⟩
      (fun _ _ => True) := by
    cases fuel with
    | zero => exact Executes.out _ _
    | succ n =>
      rw [callFun]
      simp only [mainDecl, bindParams, pure_bind]
      apply Executes.nested
      apply (MainCall.runScalarBody block cleanup n).bind
      intro r s _
      exact Executes.pure True.intro
  unfold runMain
  simp only [found]
  have safe := calls depth
  generalize h : (callFun prog fuel (mainDecl body) []).run ⟨#[], #[], depth⟩ = result at *
  obtain ⟨signal, m⟩ := result
  cases signal with
  | ok => trivial
  | error sig => cases sig with
    | returned => exact safe.elim
    | error err => cases err <;> first | trivial | exact safe.elim

end MojoGrimoire.Soundness
