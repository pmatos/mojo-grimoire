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
