import MojoGrimoire.Soundness.Execution
import MojoGrimoire.Soundness.Statement

/-!
Calling a function binds its parameters, runs its body, cleans up the
locals the body leaves and then runs what dies once the call returns. A
run calls `main` with no arguments, whatever other functions the program
declares. Each step is safe when the one before it leaves a state that
the next accepts.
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

end MainCall

/-- Running a body from the variables `env` with fuel `fuel` falls through
into the cleanup of the locals it leaves, and gives back nothing. Both
steps need hold only at the fuel that the body is given. -/
theorem runBody_of_block {prog : Program} {refs : Bool} {env : Env} {body : List Stmt}
    {m : Machine} {post : Env → Array Value → Prop} {done : Array Value → Prop} (fuel : Nat)
    (block : ∀ n, fuel = n + 1 → Executes (execBlock prog n refs env body) m post)
    (cleanup : ∀ n env' (s : Machine), fuel = n + 1 → post env' s.store →
      Executes (destroyOwned prog n env') s (fun _ store => done store)) :
    Executes (runBody prog fuel refs env body) m (fun r store => r = .value .none ∧ done store) := by
  cases fuel with
  | zero => exact Executes.out _ _
  | succ n =>
    have inner : Executes (do
        let env' ← execBlock prog n refs env body
        destroyOwned prog n env'
        pure (Result.value .none)) m (fun r store => r = .value .none ∧ done store) :=
      (block n rfl).bind fun env' s ok => (cleanup n env' s rfl ok).bind fun _ _ fin =>
        Executes.pure ⟨rfl, fin⟩
    have guarded := inner.nested 1
    intro d
    have actual := guarded d
    generalize h : (nested 1 (do
      let env' ← execBlock prog n refs env body
      destroyOwned prog n env'
      pure (Result.value .none))).run {m with depth := d} = r at actual
    obtain ⟨signal, after⟩ := r
    rw [runBody, runReadBind]
    change ExecResult d _ ((tryCatch _ _ : EvalM Result).run {m with depth := d})
    rw [MainCall.runCatch, h]
    cases signal with
    | ok => exact actual
    | error e => cases e with
      | returned => exact actual.elim
      | error => exact actual

/-- Calling `fd` with the arguments `args` is safe when binding them, running
the body from the variables they give, and then running `fin` on what it
gives back are each safe at the fuel the call gives them. -/
theorem callFun_of_body {prog : Program} {fd : FunDecl} {args : List Arg}
    {fin : Result → List Arg → EvalM Unit} {m : Machine} {bound : Env → Array Value → Prop}
    {returned : Result → Array Value → Prop} {post : Result → Array Value → Prop} (fuel : Nat)
    (bind : Executes (bindParams fd.params args) m bound)
    (body : ∀ n env (s : Machine), fuel = n + 1 → bound env s.store →
      Executes (runBody prog n fd.origin.isSome env fd.body) s returned)
    (finish : ∀ n r (s : Machine), fuel = n + 1 → returned r s.store →
      Executes (fin r args) s (fun _ store => post r store)) :
    Executes (callFun prog fuel fd args fin) m post := by
  cases fuel with
  | zero => exact Executes.out _ _
  | succ n =>
    rw [callFun]
    apply Executes.nested 1
    apply bind.bind
    intro env s ok
    apply (body n env s rfl ok).bind
    intro r t done
    apply (finish n r t rfl done).bind
    intro _ u fin
    exact Executes.pure fin

/-- A program whose `main` takes no parameters, and whose body is safe from
no variables and an empty store at every fuel, runs to an allowed outcome
at every fuel and every call-stack depth, whatever other functions it
declares. -/
theorem runMain_of_body {prog : Program} {fd : FunDecl}
    (found : findFun prog "main" = some fd) (params : fd.params = [])
    {returned : Result → Array Value → Prop}
    (body : ∀ n (m : Machine), m.store = #[] →
      Executes (runBody prog n fd.origin.isSome [] fd.body) m returned)
    (fuel depth : Nat) : Allowed (runMain prog fuel depth) := by
  have calls : Executes (callFun prog fuel fd []) ⟨#[], #[], 0⟩ (fun _ _ => True) := by
    apply callFun_of_body (bound := fun env store => env = [] ∧ store = #[]) fuel
    · rw [params]
      exact Executes.pure ⟨rfl, rfl⟩
    · rintro n _ s - ⟨rfl, empty⟩
      exact body n s empty
    · intro _ _ _ _ _
      exact Executes.pure True.intro
  unfold runMain
  simp only [found]
  have safe := calls depth
  generalize h : (callFun prog fuel fd []).run ⟨#[], #[], depth⟩ = result at *
  obtain ⟨signal, m⟩ := result
  cases signal with
  | ok => trivial
  | error sig => cases sig with
    | returned => exact safe.elim
    | error err => cases err <;> first | trivial | exact safe.elim

/-- A `main` whose body and final cleanup are safe from no variables and an
empty store at every fuel is a case of `runMain_of_body`. -/
theorem runMain_of_block {prog : Program} {fd : FunDecl}
    (found : findFun prog "main" = some fd) (params : fd.params = [])
    {post : Env → Array Value → Prop}
    (block : ∀ n (m : Machine), m.store = #[] →
      Executes (execBlock prog n fd.origin.isSome [] fd.body) m post)
    (cleanup : ∀ n env (s : Machine), post env s.store →
      Executes (destroyOwned prog n env) s (fun _ _ => True)) (fuel depth : Nat) :
    Allowed (runMain prog fuel depth) :=
  runMain_of_body found params (fun n m empty => runBody_of_block (done := fun _ => True) n
    (fun k _ => block k m empty) (fun k env s _ ok => cleanup k env s ok)) fuel depth

end MojoGrimoire.Soundness
