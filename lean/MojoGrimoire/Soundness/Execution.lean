import MojoGrimoire.Soundness.ReadOnly

/-!
Postconditions for statement and block execution. A successful call can
allocate or update its store and emit output. It returns the stack depth
it borrowed. Fuel or stack exhaustion may stop it at any intermediate
step, including a nested operation.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Interp

/-- A successful computation gives a result and store satisfying the
postcondition, and returns all stack levels. Exhaustion may occur earlier. -/
def ExecResult {α : Type} (depth : Nat) (post : α → Array Value → Prop) :
    Except Signal α × Machine → Prop
  | (.ok a, m) => m.depth = depth ∧ post a m.store
  | (.error (.error .outOfFuel), _) => True
  | (.error _, _) => False

/-- The stateful computation satisfies its postcondition at every depth. -/
def Executes {α : Type} (act : EvalM α) (m : Machine) (post : α → Array Value → Prop) : Prop :=
  ∀ depth, ExecResult depth post (act.run {m with depth})

/-- The actual run at its starting depth has the specified result. -/
theorem Executes.run {α : Type} {act : EvalM α} {m post} (exec : Executes act m post) :
    ExecResult m.depth post (act.run m) := exec m.depth

/-- Returning a value preserves the store. -/
theorem Executes.pure {α : Type} {a : α} {m : Machine} {post}
    (h : post a m.store) : Executes (pure a) m post := fun _ => ⟨rfl, h⟩

/-- The resource error meets every postcondition on successful execution. -/
theorem Executes.out {α : Type} (m : Machine) (post : α → Array Value → Prop) :
    Executes (fail .outOfFuel) m post := fun _ => True.intro

/-- A read-only typed expression can enter a stateful continuation. -/
theorem ReadOnly.executes {α : Type} {a : α} {m : Machine} {act : EvalM α}
    (read : ReadOnly act m a) : Executes act m (fun w store => w = a ∧ store = m.store) := by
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
theorem Executes.bind {α β : Type} {x : EvalM α} {f : α → EvalM β} {m q post}
    (first : Executes x m q)
    (next : ∀ a (state : Machine), q a state.store → Executes (f a) state post) :
    Executes (x >>= f) m post := by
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
    | returned v => exact prior.elim
    | error err => cases err <;> first | trivial | exact prior.elim

/-- A read-only prefix passes its fixed result to a stateful continuation
in the same machine at each depth. -/
theorem ReadOnly.bindExec {α β : Type} {x : EvalM α} {f : α → EvalM β} {m a post}
    (read : ReadOnly x m a) (next : Executes (f a) m post) : Executes (x >>= f) m post := by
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

/-- A postcondition can forget details of a successful run. -/
theorem Executes.weaken {α : Type} {x : EvalM α} {m q post} (exec : Executes x m q)
    (imp : ∀ a store, q a store → post a store) : Executes x m post := by
  intro depth
  have prior := exec depth
  generalize h : x.run {m with depth} = res at prior ⊢
  obtain ⟨r, s⟩ := res
  cases r with
  | ok a => exact ⟨prior.1, imp a s.store prior.2⟩
  | error sig => cases sig with
    | returned v => exact prior.elim
    | error err => cases err <;> first | trivial | exact prior.elim

/-- Charging the nested call's stack levels preserves every postcondition
on the result and store. -/
theorem Executes.nested {α : Type} {x : EvalM α} {m post} (levels : Nat)
    (exec : Executes x m post) : Executes (nested levels x) m post := by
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
      | returned v => exact prior.elim
      | error err => cases err <;> first | trivial | exact prior.elim

end MojoGrimoire.Soundness
