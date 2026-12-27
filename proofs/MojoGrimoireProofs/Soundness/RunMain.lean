import MojoGrimoireProofs.Soundness.Execution
import MojoGrimoire.Soundness.Statement

/-!
Calling a function binds its parameters, runs its body, cleans up the
locals the body leaves and then runs what dies once the call returns. A
run calls `main` with no arguments, whatever other functions the program
declares. Each step is safe when the one before it leaves a state that
the next accepts. A `return` leaves the body with its value, skipping the
cleanup at the end of the body.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- Running a body from the variables `env` with fuel `fuel` either falls
through into the cleanup of the locals it leaves, and gives back nothing,
or returns, and gives back what `ret` describes. Both steps need hold only
at the fuel that the body is given. -/
theorem runBody_of_block {prog : Program} {refs : Bool} {env : Env} {body : List Stmt}
    {m : Machine} {post : Env → Array Value → Prop} {done : Array Value → Prop}
    {ret : Result → Array Value → Prop} (fuel : Nat)
    (block : ∀ n, fuel = n + 1 → Executes (execBlock prog n refs (frameMark :: env) body) m post ret)
    (cleanup : ∀ n env' (s : Machine), fuel = n + 1 → post env' s.store →
      Executes (destroyOwned prog n env') s (fun _ store => done store)) :
    Executes (runBody prog fuel refs env body) m
      (fun r store => (r = .value .none ∧ done store) ∨ ret r store) := by
  cases fuel with
  | zero => exact Executes.out _ _
  | succ n =>
    have inner : Executes (do
        let env' ← execBlock prog n refs (frameMark :: env) body
        destroyOwned prog n env'
        pure (Result.value .none)) m (fun r store => (r = .value .none ∧ done store) ∨ ret r store) ret :=
      (block n rfl).bind fun env' s ok => (cleanup n env' s rfl ok).noReturn.bind fun _ _ fin =>
        Executes.pure (.inl ⟨rfl, fin⟩)
    have guarded := inner.nested 1
    intro d writable
    have actual := guarded d writable
    generalize h : (nested 1 (do
      let env' ← execBlock prog n refs (frameMark :: env) body
      destroyOwned prog n env'
      pure (Result.value .none))).solo {m with depth := d, deferred := []} = r at actual
    obtain ⟨signal, after⟩ := r
    rw [runBody, runReadBind]
    change ExecResult d _ _ ((tryCatch _ _ : EvalM Result).solo {m with depth := d, deferred := []})
    rw [runTryCatch, h]
    case exits => exact fun _ => rfl
    cases signal with
    | ok => exact actual
    | error e => cases e with
      | returned r => exact ⟨⟨rfl, actual.1.1, actual.2 trivial⟩, .inr actual.1.2⟩
      | exited _ | restarted => exact actual.1.elim
      | raised _ => exact actual.1.elim
      | outside _ => exact ⟨trivial, nofun⟩
      | error err => cases err <;> first | exact ⟨trivial, nofun⟩ | exact actual.1.elim

/-- The type of the errors that a function raises has no effect on a body that
raises none. -/
theorem Executes.leaving {α : Type} {prog : Program} {fd : FunDecl} {call : FunDecl → List Arg → EvalM Result} {act : EvalM α}
    {m : Machine} {post : α → Array Value → Prop} {ret : Result → Array Value → Prop} (exec : Executes act m post ret) :
    Executes (leavingAs prog fd call act) m post ret := by
  intro depth writable
  unfold leavingAs
  rw [runReadBind]
  change ExecResult depth post ret ((tryCatch act _ : EvalM α).solo {m with depth, deferred := []})
  rw [runTryCatch]
  case exits => exact fun _ => rfl
  have prior := exec depth writable
  generalize act.solo {m with depth, deferred := []} = res at prior ⊢
  obtain ⟨r, s⟩ := res
  cases r with
  | ok a => exact prior
  | error sig =>
    cases sig with
    | raised e => exact prior.1.elim
    | _ => exact prior

/-- Calling `fd` with the arguments `args` is safe when binding them, running
the body from the variables they give, and then running `fin` on what it
gives back are each safe at the fuel the call gives them. -/
theorem callFun_of_body {prog : Program} {fd : FunDecl} {args : List Arg}
    {fin : Result → List Arg → EvalM Unit} {raised : List Arg → EvalM Unit} {m : Machine} {bound : Env → Array Value → Prop}
    {returned : Result → Array Value → Prop} {post : Result → Array Value → Prop} (fuel : Nat)
    (gather : isGather fd.name = false ∧ isCopyMaker fd.name = false ∧ isConstantMaker fd.name = false) (noOut : fd.params.find? (·.conv == .out) = none)
    (bind : Executes (registerArgs prog fd args >>= bindParams prog (fuel - 1) fd.params) m bound)
    (body : ∀ n env (s : Machine), fuel = n + 1 → bound env s.store →
      Executes (runBody prog n fd.origin.isSome env fd.body) s returned)
    (finish : ∀ n r (s : Machine), fuel = n + 1 → returned r s.store →
      Executes (fin r args) s (fun _ store => post r store))
    (narrow : ∀ (r : Result) (s : Array Value), post r s → post r.narrow s) :
    Executes (callFun prog fuel fd args fin raised) m post := by
  cases fuel with
  | zero => exact Executes.out _ _
  | succ n =>
    rw [callFun]
    apply Executes.nested 1
    rw [ite_eq_right (by simp [gather.1, Check.givesCopy_none gather.2.1])]
    unfold releasingBacks
    apply Executes.releasing
    rw [← bind_assoc]
    apply bind.bind
    intro env s ok
    simp only [outResult_none noOut, bodyProgram, gather.2.2, Bool.false_eq_true, ite_false]
    apply (body n env s rfl ok).leaving.releasing.bind
    intro r t done
    apply (finish n r t rfl done).bind
    intro _ u fin
    exact Executes.pure (narrow r u.store fin)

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
  have named : fd.name = "main" := by
    simp only [findFun, show "main".startsWith "#" = false by decide +kernel, Bool.not_false, ite_true, Option.orElse_eq_orElse,
      Option.orElse_eq_or, Option.or_none] at found
    simpa using List.find?_some found
  have calls : ∀ m : Machine, m.store = #[] → Executes (callFun prog fuel fd []) m (fun _ _ => True) := by
    intro m empty
    apply callFun_of_body (bound := fun env store => env = [] ∧ store = #[])
      (narrow := fun _ _ _ => trivial) fuel (by rw [named]; decide +kernel) (by
      rw [params]; rfl)
    · have none : registerArgs prog fd [] = pure [] := by
        simp [registerArgs, params, registerArgs.go]
      rw [none, pure_bind, params]
      exact Executes.pure ⟨rfl, empty⟩
    · rintro n _ s - ⟨rfl, empty⟩
      exact body n s empty
    · intro _ _ _ _ _
      exact Executes.pure True.intro
  simp only [runMain, runMainIn, Program.indexed_eq, found]
  have safe := (calls ⟨#[], #[], depth, Thunk.mk fun _ => trivialStructs prog.structs, none, [], some {},
    .ofStructs prog.structs prog.decorators, {}⟩ rfl).run rfl ⟨rfl, rfl, rfl⟩
  generalize run : (callFun prog fuel fd []).solo _ = result at safe
  obtain ⟨signal, m⟩ := result
  have alone := runThreads_solo (prog := prog) (fuel := fuel) (x := callFun prog fuel fd []) rfl rfl rfl
    (by rw [run]; rintro ⟨⟩; exact safe.1.elim)
  rw [run] at alone
  have last : finishRun prog fuel (fuel + 1) (signal, m) = (signal, m) := by
    cases signal with
    | ok => exact finishRun_none _ _ _ _ safe.1.2.2.2.2
    | error sig => cases sig with
      | returned | outside _ | restarted | exited _ => exact finishRun_broken _ _ _ rfl
      | raised _ => exact safe.1.elim
      | error err => cases err <;> first | exact finishRun_broken _ _ _ rfl | exact safe.1.elim
  rw [runMainIn.runs_once (r := (signal, m)) (by rw [alone]; exact last) (by rintro ⟨⟩; exact safe.1.elim)]
  cases signal with
  | ok => trivial
  | error sig => cases sig with
    | returned => exact safe.1.2.elim
    | exited _ | raised _ | restarted => exact safe.1.elim
    | outside _ => trivial
    | error err => cases err <;> first | trivial | exact safe.1.elim

end MojoGrimoire.Soundness
