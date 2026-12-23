import MojoGrimoireProofs.Soundness.Execution

/-!
Runs described by the whole machine they leave. `Executes` describes the
store that a successful run leaves; `RunsAs` describes the machine, the
lines printed with the store, so that the order of two runs shows in what
they print as well as in what they write. A run may stop for lack of fuel
or stack, or at an index out of bounds, at any step; it does not `return`,
and it is never stuck.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Interp

/-- The second computation runs from the machine the first leaves. -/
theorem RunsAs.bind {α β : Type} {x : EvalM α} {f : α → EvalM β} {m : Machine}
    {q : α → Machine → Prop} {post : β → Machine → Prop} (first : RunsAs x m q)
    (next : ∀ a s, q a s → RunsAs (f a) s post) : RunsAs (x >>= f) m post := by
  intro depth
  rw [runReadBind]
  have prior := first depth
  generalize x.run {m with depth} = res at prior ⊢
  obtain ⟨r, s⟩ := res
  cases r with
  | ok a =>
    obtain ⟨same, ok⟩ := prior
    subst same
    exact next a _ ok s.depth
  | error sig =>
    cases sig with
    | returned v => exact prior
    | exited _ => exact prior.elim
    | error err => cases err <;> first | trivial | exact prior.elim

/-- A postcondition can forget details of a run. -/
theorem RunsAs.weaken {α : Type} {x : EvalM α} {m : Machine} {q post : α → Machine → Prop}
    (run : RunsAs x m q) (imp : ∀ a s, q a s → post a s) : RunsAs x m post := by
  intro depth
  have prior := run depth
  generalize x.run {m with depth} = res at prior ⊢
  obtain ⟨r, s⟩ := res
  cases r with
  | ok a => exact ⟨prior.1, imp _ _ prior.2⟩
  | error sig =>
    cases sig with
    | returned v => exact prior
    | exited _ => exact prior.elim
    | error err => cases err <;> first | trivial | exact prior.elim

/-- Taking stack levels for a computation keeps what it meets. -/
theorem RunsAs.nested {α : Type} {x : EvalM α} {m : Machine} {post : α → Machine → Prop}
    (levels : Nat) (run : RunsAs x m post) : RunsAs (nested levels x) m post := by
  intro depth
  rw [runReadNested]
  split
  · trivial
  · rename_i enough
    change ¬ depth < levels at enough
    rw [runReadBind]
    have prior := run (depth - levels)
    generalize x.run {m with depth := depth - levels} = res at prior ⊢
    obtain ⟨r, s⟩ := res
    cases r with
    | ok a =>
      obtain ⟨same, ok⟩ := prior
      change s.depth + levels = depth ∧ post a {{s with depth := s.depth + levels} with depth := m.depth}
      exact ⟨by omega, ok⟩
    | error sig =>
      cases sig with
      | returned v => exact prior
      | exited _ => exact prior.elim
      | error err => cases err <;> first | trivial | exact prior.elim

/-- A read-only prefix passes its result to what follows, from the same
machine. -/
theorem ReadOnly.bindRuns {α β : Type} {x : EvalM α} {f : α → EvalM β} {m : Machine} {a : α}
    {post : β → Machine → Prop} (read : ReadOnly x m a) (next : RunsAs (f a) m post) :
    RunsAs (x >>= f) m post :=
  read.runs.bind fun _ _ ⟨eq, same⟩ => eq ▸ same ▸ next

/-- A run described by its machine is described by its store. -/
theorem RunsAs.executes {α : Type} {x : EvalM α} {m : Machine} {post : α → Array Value → Prop}
    (run : RunsAs x m fun a s => post a s.store) : Executes x m post := by
  intro depth
  have prior := run depth
  generalize x.run {m with depth} = res at prior ⊢
  obtain ⟨r, s⟩ := res
  cases r with
  | ok a => exact prior
  | error sig =>
    cases sig with
    | returned v => exact prior
    | exited _ => exact prior.elim
    | error err => cases err <;> first | trivial | exact prior.elim

/-- A run described by its store is described by its machine. -/
theorem Executes.runs {α : Type} {x : EvalM α} {m : Machine} {post : α → Array Value → Prop}
    (exec : Executes x m post) : RunsAs x m fun a s => post a s.store := by
  intro depth
  have prior := exec depth
  generalize x.run {m with depth} = res at prior ⊢
  obtain ⟨r, s⟩ := res
  cases r with
  | ok a => exact prior
  | error sig =>
    cases sig with
    | returned v => exact prior.elim
    | exited _ => exact prior.elim
    | error err => cases err <;> first | trivial | exact prior.elim

end MojoGrimoire.Soundness
