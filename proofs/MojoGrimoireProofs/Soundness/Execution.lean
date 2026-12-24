import MojoGrimoireProofs.Soundness.ReadOnly

/-!
Postconditions for statement and block execution. A successful call can
allocate or update its store and emit output. It returns the stack depth
it borrowed. At any intermediate step, including a nested operation, it
may stop for one of the reasons that soundness permits (`Ends`). A `return` stops it too, with the
result and the store that a second postcondition describes; it makes no
claim about the stack depth, which the enclosing call restores. Code with
no `return` in it uses the postcondition that no run meets.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Interp

/-- What a run may end with before it has its result: exhaustion, an index
out of bounds, a negative exponent, an operation outside the subset or an
error that the program raises. A `return` gives a result and store
satisfying `ret`. A run is never stuck, uses no address where no value is,
and calls no `exit`, and no `break` or `continue` leaves it. -/
def Ends (ret : Result → Array Value → Prop) : Signal → Array Value → Prop
  | .returned r, store => ret r store
  | .error .outOfFuel, _ | .error .indexOutOfBounds, _ | .error .negativePower, _
  | .error (.raised _), _ | .raised _, _ | .outside _, _ => True
  | .error (.stuck _), _ | .error (.noValueAt ..), _ | .error (.exited _), _ | .exited _, _ => False

/-- A postcondition for a `return` can forget details. -/
theorem Ends.mono {ret ret' : Result → Array Value → Prop} (imp : ∀ r store, ret r store → ret' r store) :
    {e : Signal} → {store : Array Value} → Ends ret e store → Ends ret' e store
  | .returned r, store, h => imp r store h
  | .error .outOfFuel, _, _ | .error .indexOutOfBounds, _, _ | .error .negativePower, _, _
  | .error (.raised _), _, _ | .raised _, _, _ | .outside _, _, _ => trivial

/-- Every location of the machine may be written. A program makes some memory
that may only be read when it asks for an address, which no program of the
fragments does. -/
def Writable (m : Machine) : Prop := m.book.readOnly = []

/-- A signal that a part of a program catches and goes on after. -/
def Caught : Signal → Prop
  | .returned _ | .raised _ => True
  | _ => False

/-- A successful computation gives a result and store satisfying the
postcondition, and returns all stack levels. Any other end is one of
`Ends`. What runs next may write every location. -/
def ExecResult {α : Type} (depth : Nat) (post : α → Array Value → Prop)
    (ret : Result → Array Value → Prop := fun _ _ => False) :
    Except Signal α × Machine → Prop
  | (.ok a, m) => (m.depth = depth ∧ Writable m) ∧ post a m.store
  | (.error e, m) => Ends ret e m.store ∧ (Caught e → Writable m)

/-- The stateful computation satisfies its postconditions at every depth,
from a machine where every location may be written. -/
def Executes {α : Type} (act : EvalM α) (m : Machine) (post : α → Array Value → Prop)
    (ret : Result → Array Value → Prop := fun _ _ => False) : Prop :=
  ∀ depth, Writable m → ExecResult depth post ret (act.run {m with depth})

/-- The actual run at its starting depth has the specified result. -/
theorem Executes.run {α : Type} {act : EvalM α} {m post ret} (exec : Executes act m post ret)
    (writable : Writable m) : ExecResult m.depth post ret (act.run m) := exec m.depth writable

/-- Returning a value preserves the store. -/
theorem Executes.pure {α : Type} {a : α} {m : Machine} {post ret}
    (h : post a m.store) : Executes (pure a) m post ret := fun _ writable => ⟨⟨rfl, writable⟩, h⟩

/-- The resource error meets every postcondition on successful execution. -/
theorem Executes.out {α : Type} (m : Machine) (post : α → Array Value → Prop)
    {ret : Result → Array Value → Prop} : Executes (fail .outOfFuel) m post ret := fun _ _ => ⟨True.intro, nofun⟩

/-- An index out of bounds meets every postcondition on successful execution. -/
theorem Executes.outOfBounds {α : Type} (m : Machine) (post : α → Array Value → Prop)
    {ret : Result → Array Value → Prop} : Executes (fail .indexOutOfBounds) m post ret := fun _ _ => ⟨True.intro, nofun⟩

/-- Throwing a `return` with a result that meets `ret` meets it. -/
theorem Executes.returned {α : Type} {r : Result} {m : Machine} {post : α → Array Value → Prop}
    {ret : Result → Array Value → Prop} (h : ret r m.store) :
    Executes (throw (.returned r)) m post ret := fun _ writable => ⟨h, fun _ => writable⟩

/-- A read-only typed expression can enter a stateful continuation. -/
theorem ReadOnly.executes {α : Type} {a : α} {m : Machine} {act : EvalM α} {ret}
    (read : ReadOnly act m a) : Executes act m (fun w store => w = a ∧ store = m.store) ret := by
  intro depth writable
  rcases read depth with ok | err
  · rw [ok]
    exact ⟨⟨rfl, writable⟩, rfl, rfl⟩
  · generalize h : act.run {m with depth} = res at err ⊢
    obtain ⟨signal, state⟩ := res
    change signal = _ at err
    rw [err]
    exact ⟨trivial, nofun⟩

/-- State changes in the first computation are available to the next one. -/
theorem Executes.bind {α β : Type} {x : EvalM α} {f : α → EvalM β} {m q post ret}
    (first : Executes x m q ret)
    (next : ∀ a (state : Machine), q a state.store → Executes (f a) state post ret) :
    Executes (x >>= f) m post ret := by
  intro depth writable
  rw [runReadBind]
  have prior := first depth writable
  generalize h : x.run {m with depth} = res at prior ⊢
  obtain ⟨r, s⟩ := res
  cases r with
  | ok a =>
    obtain ⟨⟨same, writable⟩, ok⟩ := prior
    exact same ▸ (next a s ok).run writable
  | error sig => exact prior

/-- A read-only prefix passes its fixed result to a stateful continuation
in the same machine at each depth. -/
theorem ReadOnly.bindExec {α β : Type} {x : EvalM α} {f : α → EvalM β} {m a post ret}
    (read : ReadOnly x m a) (next : Executes (f a) m post ret) : Executes (x >>= f) m post ret := by
  intro depth writable
  rw [runReadBind]
  rcases read depth with ok | err
  · rw [ok]
    exact next depth writable
  · generalize h : x.run {m with depth} = res at err ⊢
    obtain ⟨signal, state⟩ := res
    change signal = _ at err
    rw [err]
    exact ⟨trivial, nofun⟩

/-- Both postconditions can forget details of a run. -/
theorem Executes.mono {α : Type} {x : EvalM α} {m q post ret ret'} (exec : Executes x m q ret)
    (imp : ∀ a store, q a store → post a store) (impRet : ∀ r store, ret r store → ret' r store) :
    Executes x m post ret' := by
  intro depth writable
  have prior := exec depth writable
  generalize h : x.run {m with depth} = res at prior ⊢
  obtain ⟨r, s⟩ := res
  cases r with
  | ok a => exact ⟨prior.1, imp a s.store prior.2⟩
  | error sig => exact ⟨prior.1.mono impRet, prior.2⟩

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
  intro depth writable
  rw [runReadNested]
  split
  · exact ⟨trivial, nofun⟩
  · rename_i enough
    change ¬ depth < levels at enough
    rw [runReadBind]
    have prior := exec (depth - levels) writable
    generalize h : x.run {m with depth := depth - levels} = res at prior ⊢
    obtain ⟨r, s⟩ := res
    cases r with
    | ok a =>
      obtain ⟨⟨same, writable⟩, ok⟩ := prior
      change (s.depth + levels = depth ∧ s.book.readOnly = []) ∧ post a s.store
      exact ⟨⟨by omega, writable⟩, ok⟩
    | error sig => exact prior

/-- A computation valid with a fixed charge of stack levels is valid at
the depth left available to its body. -/
theorem Executes.unnested {α : Type} {x : EvalM α} {m post ret} (levels : Nat)
    (exec : Executes (Interp.nested levels x) m post ret) : Executes x m post ret := by
  intro depth writable
  have run := exec (depth + levels) writable
  rw [runReadNested] at run
  simp only [show ¬ depth + levels < levels by omega, ite_false, Nat.add_sub_cancel, runReadBind] at run
  generalize result : x.run {m with depth} = res at run ⊢
  obtain ⟨signal, state⟩ := res
  cases signal with
  | ok a =>
    change (state.depth + levels = depth + levels ∧ state.book.readOnly = []) ∧ post a state.store at run
    exact ⟨⟨by omega, run.1.2⟩, run.2⟩
  | error sig => exact run

/-- If applying a pure function gives a result meeting the postcondition,
its input meets the pulled-back postcondition. -/
theorem Executes.unmap {α β : Type} {x : EvalM α} {m post ret} (f : α → β)
    (exec : Executes (x >>= fun a => Pure.pure (f a)) m post ret) :
    Executes x m (fun a store => post (f a) store) ret := by
  intro depth writable
  have run := exec depth writable
  rw [runReadBind] at run
  generalize result : x.run {m with depth} = res at run ⊢
  obtain ⟨signal, state⟩ := res
  cases signal with
  | ok a => exact run
  | error sig => exact run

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
  intro depth writable
  have prior := exec depth writable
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
    | exited _ => exact prior.1.elim
    | _ => exact prior

end MojoGrimoire.Soundness
