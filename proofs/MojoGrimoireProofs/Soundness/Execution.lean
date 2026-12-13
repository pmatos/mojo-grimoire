import MojoGrimoireProofs.Soundness.ReadOnly

/-!
Postconditions for statement and block execution. A successful call can
allocate or update its store and emit output. It returns the stack depth
it borrowed. Fuel or stack exhaustion may stop it at any intermediate
step, including a nested operation, and so may an index out of bounds,
which soundness permits. A `return` stops it too, with the
result and the store that a second postcondition describes; it makes no
claim about the stack depth, which the enclosing call restores. Code with
no `return` in it uses the postcondition that no run meets.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Interp

/-- A successful computation gives a result and store satisfying the
postcondition, and returns all stack levels. A `return` gives a result and
store satisfying `ret`. Exhaustion or an index out of bounds may occur
earlier. -/
def ExecResult {α : Type} (depth : Nat) (post : α → Array Value → Prop)
    (ret : Result → Array Value → Prop := fun _ _ => False) :
    Except Signal α × Machine → Prop
  | (.ok a, m) => m.depth = depth ∧ post a m.store
  | (.error (.returned r), m) => ret r m.store
  | (.error (.error .outOfFuel), _) | (.error (.error .indexOutOfBounds), _) => True
  | (.error _, _) => False

/-- The stateful computation satisfies its postconditions at every depth. -/
def Executes {α : Type} (act : EvalM α) (m : Machine) (post : α → Array Value → Prop)
    (ret : Result → Array Value → Prop := fun _ _ => False) : Prop :=
  ∀ depth, ExecResult depth post ret (act.run {m with depth})

/-- The actual run at its starting depth has the specified result. -/
theorem Executes.run {α : Type} {act : EvalM α} {m post ret} (exec : Executes act m post ret) :
    ExecResult m.depth post ret (act.run m) := exec m.depth

/-- Returning a value preserves the store. -/
theorem Executes.pure {α : Type} {a : α} {m : Machine} {post ret}
    (h : post a m.store) : Executes (pure a) m post ret := fun _ => ⟨rfl, h⟩

/-- The resource error meets every postcondition on successful execution. -/
theorem Executes.out {α : Type} (m : Machine) (post : α → Array Value → Prop)
    {ret : Result → Array Value → Prop} : Executes (fail .outOfFuel) m post ret := fun _ => True.intro

/-- An index out of bounds meets every postcondition on successful execution. -/
theorem Executes.outOfBounds {α : Type} (m : Machine) (post : α → Array Value → Prop)
    {ret : Result → Array Value → Prop} : Executes (fail .indexOutOfBounds) m post ret := fun _ => True.intro

/-- Throwing a `return` with a result that meets `ret` meets it. -/
theorem Executes.returned {α : Type} {r : Result} {m : Machine} {post : α → Array Value → Prop}
    {ret : Result → Array Value → Prop} (h : ret r m.store) :
    Executes (throw (.returned r)) m post ret := fun _ => h

/-- A read-only typed expression can enter a stateful continuation. -/
theorem ReadOnly.executes {α : Type} {a : α} {m : Machine} {act : EvalM α} {ret}
    (read : ReadOnly act m a) : Executes act m (fun w store => w = a ∧ store = m.store) ret := by
  intro depth
  rcases read depth with ok | err
  · rw [ok]
    exact ⟨rfl, rfl, rfl⟩
  · generalize h : act.run {m with depth} = res at err ⊢
    obtain ⟨signal, state⟩ := res
    change signal = _ at err
    rw [err]
    trivial

/-- State changes in the first computation are available to the next one. -/
theorem Executes.bind {α β : Type} {x : EvalM α} {f : α → EvalM β} {m q post ret}
    (first : Executes x m q ret)
    (next : ∀ a (state : Machine), q a state.store → Executes (f a) state post ret) :
    Executes (x >>= f) m post ret := by
  intro depth
  rw [runReadBind]
  have prior := first depth
  generalize h : x.run {m with depth} = res at prior ⊢
  obtain ⟨r, s⟩ := res
  cases r with
  | ok a =>
    obtain ⟨same, ok⟩ := prior
    exact same ▸ (next a s ok).run
  | error sig =>
    cases sig with
    | returned v => exact prior
    | exited _ => exact prior.elim
    | error err => cases err <;> first | trivial | exact prior.elim

/-- A read-only prefix passes its fixed result to a stateful continuation
in the same machine at each depth. -/
theorem ReadOnly.bindExec {α β : Type} {x : EvalM α} {f : α → EvalM β} {m a post ret}
    (read : ReadOnly x m a) (next : Executes (f a) m post ret) : Executes (x >>= f) m post ret := by
  intro depth
  rw [runReadBind]
  rcases read depth with ok | err
  · rw [ok]
    exact next depth
  · generalize h : x.run {m with depth} = res at err ⊢
    obtain ⟨signal, state⟩ := res
    change signal = _ at err
    rw [err]
    trivial

/-- Both postconditions can forget details of a run. -/
theorem Executes.mono {α : Type} {x : EvalM α} {m q post ret ret'} (exec : Executes x m q ret)
    (imp : ∀ a store, q a store → post a store) (impRet : ∀ r store, ret r store → ret' r store) :
    Executes x m post ret' := by
  intro depth
  have prior := exec depth
  generalize h : x.run {m with depth} = res at prior ⊢
  obtain ⟨r, s⟩ := res
  cases r with
  | ok a => exact ⟨prior.1, imp a s.store prior.2⟩
  | error sig => cases sig with
    | returned v => exact impRet v s.store prior
    | exited _ => exact prior.elim
    | error err => cases err <;> first | trivial | exact prior.elim

/-- A postcondition can forget details of a successful run. -/
theorem Executes.weaken {α : Type} {x : EvalM α} {m q post ret} (exec : Executes x m q ret)
    (imp : ∀ a store, q a store → post a store) : Executes x m post ret :=
  exec.mono imp fun _ _ h => h

/-- Code that never returns meets every postcondition for a `return`. -/
theorem Executes.noReturn {α : Type} {x : EvalM α} {m post ret} (exec : Executes x m post) :
    Executes x m post ret :=
  exec.mono (fun _ _ h => h) fun _ _ h => h.elim

/-- Charging the nested call's stack levels preserves every postcondition
on the result and store. -/
theorem Executes.nested {α : Type} {x : EvalM α} {m post ret} (levels : Nat)
    (exec : Executes x m post ret) : Executes (nested levels x) m post ret := by
  intro depth
  rw [runReadNested]
  split
  · trivial
  · rename_i enough
    change ¬ depth < levels at enough
    rw [runReadBind]
    have prior := exec (depth - levels)
    generalize h : x.run {m with depth := depth - levels} = res at prior ⊢
    obtain ⟨r, s⟩ := res
    cases r with
    | ok a =>
      obtain ⟨same, ok⟩ := prior
      change s.depth + levels = depth ∧ post a s.store
      exact ⟨by omega, ok⟩
    | error sig =>
      cases sig with
      | returned v => exact prior
      | exited _ => exact prior.elim
      | error err => cases err <;> first | trivial | exact prior.elim

/-- A computation valid with a fixed charge of stack levels is valid at
the depth left available to its body. -/
theorem Executes.unnested {α : Type} {x : EvalM α} {m post ret} (levels : Nat)
    (exec : Executes (Interp.nested levels x) m post ret) : Executes x m post ret := by
  intro depth
  have run := exec (depth + levels)
  rw [runReadNested] at run
  simp only [show ¬ depth + levels < levels by omega, ite_false, Nat.add_sub_cancel, runReadBind] at run
  generalize result : x.run {m with depth} = res at run ⊢
  obtain ⟨signal, state⟩ := res
  cases signal with
  | ok a =>
    change state.depth + levels = depth + levels ∧ post a state.store at run
    exact ⟨by omega, run.2⟩
  | error sig =>
    cases sig with
    | returned v => exact run
    | exited _ => exact run
    | error err => cases err <;> exact run

/-- If applying a pure function gives a result meeting the postcondition,
its input meets the pulled-back postcondition. -/
theorem Executes.unmap {α β : Type} {x : EvalM α} {m post ret} (f : α → β)
    (exec : Executes (x >>= fun a => Pure.pure (f a)) m post ret) :
    Executes x m (fun a store => post (f a) store) ret := by
  intro depth
  have run := exec depth
  rw [runReadBind] at run
  generalize result : x.run {m with depth} = res at run ⊢
  obtain ⟨signal, state⟩ := res
  cases signal with
  | ok a => exact run
  | error sig =>
    cases sig with
    | returned v => exact run
    | exited _ => exact run
    | error err => cases err <;> exact run

/-- Running `tryCatch x handler` runs `x`, and `handler` on the signal
that stops it. -/
theorem runTryCatch {α : Type} (x : EvalM α) (handler : Signal → EvalM α) (m : Machine) :
    (tryCatch x handler).run m =
      match x.run m with
      | (.ok a, s) => (.ok a, s)
      | (.error e, s) => (handler e).run s := by
  cases h : x.run m with
  | mk r s =>
    change x m = (r,s) at h
    change ExceptT.tryCatch x handler m = _
    cases r <;> simp only [ExceptT.tryCatch, ExceptT.mk, bind, StateT.bind, h] <;> rfl

/-- An iteration of a loop's body that no `break` or `continue` leaves
goes on to the loop's next test, with what the body meets. -/
theorem Executes.iterate {α : Type} {act : EvalM α} {m post ret} (exec : Executes act m post ret) :
    Executes (Interp.iterate act) m (fun b store => b = true ∧ ∃ a, post a store) ret := by
  intro depth
  have prior := exec depth
  unfold Interp.iterate
  rw [runReadBind]
  change ExecResult depth _ ret ((tryCatch _ _ : EvalM Bool).run {m with depth})
  rw [runTryCatch, runReadBind]
  generalize act.run {m with depth} = res at prior ⊢
  obtain ⟨r, s⟩ := res
  cases r with
  | ok a => exact ⟨prior.1, rfl, a, prior.2⟩
  | error sig =>
    cases sig with
    | returned v => exact prior
    | exited _ => exact prior.elim
    | error err => cases err <;> first | trivial | exact prior.elim

end MojoGrimoire.Soundness
