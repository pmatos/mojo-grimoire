import MojoGrimoireProofs.Soundness.Execution

/-!
Runs described by the whole machine they leave. `Executes` describes the
store that a successful run leaves; `RunsAs` describes the machine, the
lines printed with the store, so that the order of two runs shows in what
they print as well as in what they write. A run may stop at any step for a
reason that soundness permits (`Ends`); it does not `return`, and it is
never stuck.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Interp

/-- The end of a run started at the stack depth `depth`, described from
the depth `start`: a successful run gives back every level it took, and
meets `post` on its result and the machine it leaves, at the depth
`start`; an end that soundness permits (`Ends`) meets every postcondition.
What runs next may write every location. -/
def RunEnd {α : Type} (start depth : Nat) (post : α → Machine → Prop) :
    Except Signal α × Machine → Prop
  | (.ok a, s) => (s.depth = depth ∧ Writable s) ∧ post a {s with depth := start}
  | (.error e, s) => Ends (fun _ _ => False) e s.store ∧ (Caught e → Writable s)

/-- The computation `act`, run from the machine `m`, where every location may
be written, at any stack depth,
meets `post` on its result and on the machine it leaves, or stops for a
reason that soundness permits. -/
def RunsAs {α : Type} (act : EvalM α) (m : Machine) (post : α → Machine → Prop) : Prop :=
  ∀ depth, Writable m → RunEnd m.depth depth post (act.run {m with depth})

/-- A value given at once meets the postcondition that holds of it. -/
theorem RunsAs.pure {α : Type} {a : α} {m : Machine} {post : α → Machine → Prop} (h : post a m) :
    RunsAs (pure a) m post := fun _ writable => ⟨⟨rfl, writable⟩, h⟩

/-- The second computation runs from the machine the first leaves. -/
theorem RunsAs.bind {α β : Type} {x : EvalM α} {f : α → EvalM β} {m : Machine}
    {q : α → Machine → Prop} {post : β → Machine → Prop} (first : RunsAs x m q)
    (next : ∀ a s, q a s → RunsAs (f a) s post) : RunsAs (x >>= f) m post := by
  intro depth writable
  rw [runReadBind]
  have prior := first depth writable
  generalize x.run {m with depth} = res at prior ⊢
  obtain ⟨r, s⟩ := res
  cases r with
  | ok a =>
    obtain ⟨⟨same, writable⟩, ok⟩ := prior
    subst same
    exact next a _ ok s.depth writable
  | error sig => exact prior

/-- A postcondition can forget details of a run. -/
theorem RunsAs.weaken {α : Type} {x : EvalM α} {m : Machine} {q post : α → Machine → Prop}
    (run : RunsAs x m q) (imp : ∀ a s, q a s → post a s) : RunsAs x m post := by
  intro depth writable
  have prior := run depth writable
  generalize x.run {m with depth} = res at prior ⊢
  obtain ⟨r, s⟩ := res
  cases r with
  | ok a => exact ⟨prior.1, imp _ _ prior.2⟩
  | error sig => exact prior

/-- Taking stack levels for a computation keeps what it meets. -/
theorem RunsAs.nested {α : Type} {x : EvalM α} {m : Machine} {post : α → Machine → Prop}
    (levels : Nat) (run : RunsAs x m post) : RunsAs (nested levels x) m post := by
  intro depth writable
  rw [runReadNested]
  split
  · exact ⟨trivial, nofun⟩
  · rename_i enough
    change ¬ depth < levels at enough
    rw [runReadBind]
    have prior := run (depth - levels) writable
    generalize x.run {m with depth := depth - levels} = res at prior ⊢
    obtain ⟨r, s⟩ := res
    cases r with
    | ok a =>
      obtain ⟨⟨same, writable⟩, ok⟩ := prior
      change (s.depth + levels = depth ∧ s.book.readOnly = []) ∧ post a {{s with depth := s.depth + levels} with depth := m.depth}
      exact ⟨⟨by omega, writable⟩, ok⟩
    | error sig => exact prior

/-- A read-only computation leaves the machine as it was. -/
theorem ReadOnly.runs {α : Type} {x : EvalM α} {m : Machine} {a : α} (read : ReadOnly x m a) :
    RunsAs x m (fun b s => b = a ∧ s = m) := by
  intro depth writable
  rcases read depth with ok | err
  · rw [ok]
    exact ⟨⟨rfl, writable⟩, rfl, rfl⟩
  · generalize x.run {m with depth} = res at err ⊢
    obtain ⟨signal, state⟩ := res
    change signal = _ at err
    rw [err]
    exact ⟨trivial, nofun⟩

/-- A read-only prefix passes its result to what follows, from the same
machine. -/
theorem ReadOnly.bindRuns {α β : Type} {x : EvalM α} {f : α → EvalM β} {m : Machine} {a : α}
    {post : β → Machine → Prop} (read : ReadOnly x m a) (next : RunsAs (f a) m post) :
    RunsAs (x >>= f) m post :=
  read.runs.bind fun _ _ ⟨eq, same⟩ => eq ▸ same ▸ next

/-- A run described by its machine is described by its store. -/
theorem RunsAs.executes {α : Type} {x : EvalM α} {m : Machine} {post : α → Array Value → Prop}
    (run : RunsAs x m fun a s => post a s.store) : Executes x m post := by
  intro depth writable
  have prior := run depth writable
  generalize x.run {m with depth} = res at prior ⊢
  obtain ⟨r, s⟩ := res
  cases r with
  | ok a => exact prior
  | error sig => exact prior

/-- A run described by its store is described by its machine. -/
theorem Executes.runs {α : Type} {x : EvalM α} {m : Machine} {post : α → Array Value → Prop}
    (exec : Executes x m post) : RunsAs x m fun a s => post a s.store := by
  intro depth writable
  have prior := exec depth writable
  generalize x.run {m with depth} = res at prior ⊢
  obtain ⟨r, s⟩ := res
  cases r with
  | ok a => exact prior
  | error sig => exact prior

/-- A run whose temporaries are released if it raises meets what it meets
on its own, when the release always runs to its end. -/
theorem RunsAs.releasing {α : Type} {x : EvalM α} {release : EvalM Unit} {m : Machine} {post : α → Machine → Prop}
    (run : RunsAs x m post) (safe : ∀ s, RunsAs release s fun _ _ => True) :
    RunsAs (releasing release x) m post := by
  intro depth writable
  unfold Interp.releasing
  rw [runReadBind]
  change RunEnd m.depth depth post ((tryCatch x _ : EvalM α).run {m with depth})
  rw [runTryCatch]
  have prior := run depth writable
  generalize x.run {m with depth} = res at prior ⊢
  obtain ⟨r, s⟩ := res
  cases r with
  | ok a => exact prior
  | error sig =>
    cases sig with
    | raised e =>
      dsimp only
      rw [runReadBind]
      change RunEnd m.depth depth post ((release >>= fun _ => throw (.raised e)).run {s with depth := depth})
      rw [runReadBind]
      have writable : Writable s := prior.2 trivial
      have last := safe s depth writable
      generalize release.run {s with depth := depth} = res at last ⊢
      obtain ⟨r, s'⟩ := res
      cases r with
      | ok a => exact ⟨trivial, fun _ => last.1.2⟩
      | error sig => exact last
    | _ => exact prior

end MojoGrimoire.Soundness
