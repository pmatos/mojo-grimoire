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

end MojoGrimoire.Soundness
