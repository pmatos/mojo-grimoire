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
the machine `start`: a successful run gives back every level it took, leaves
nothing to die later, and meets `post` on its result and the machine it
leaves, at the depth of `start` and with what `start` leaves to die; an end
that soundness permits (`Ends`) meets every postcondition. What runs next may
write every location. -/
def RunEnd {α : Type} (start : Machine) (depth : Nat) (post : α → Machine → Prop) :
    Except Signal α × Machine → Prop
  | (.ok a, s) => (s.depth = depth ∧ s.deferred = [] ∧ Writable s) ∧
    post a {s with depth := start.depth, deferred := start.deferred}
  | (.error e, s) => Ends (fun _ _ => False) e s ∧ (Caught e → Writable s)

/-- The computation `act`, run from the machine `m`, where every location may
be written, at any stack depth,
meets `post` on its result and on the machine it leaves, or stops for a
reason that soundness permits. -/
def RunsAs {α : Type} (act : EvalM α) (m : Machine) (post : α → Machine → Prop) : Prop :=
  ∀ depth, Writable m → RunEnd m depth post (act.solo {m with depth, deferred := []})

/-- A value given at once meets the postcondition that holds of it. -/
theorem RunsAs.pure {α : Type} {a : α} {m : Machine} {post : α → Machine → Prop} (h : post a m) :
    RunsAs (pure a) m post := fun _ writable => ⟨⟨rfl, rfl, writable⟩, h⟩

/-- The second computation runs from the machine the first leaves. -/
theorem RunsAs.bind {α β : Type} {x : EvalM α} {f : α → EvalM β} {m : Machine}
    {q : α → Machine → Prop} {post : β → Machine → Prop} (first : RunsAs x m q)
    (next : ∀ a s, q a s → RunsAs (f a) s post) : RunsAs (x >>= f) m post := by
  intro depth writable
  rw [runReadBind]
  have prior := first depth writable
  generalize x.solo {m with depth, deferred := []} = res at prior ⊢
  obtain ⟨r, s⟩ := res
  cases r with
  | ok a =>
    obtain ⟨same, ok⟩ := prior
    obtain ⟨rfl, none, writable⟩ := same
    have run := next a _ ok s.depth writable
    rwa [show ({s with depth := s.depth, deferred := []} : Machine) = s by rw [← none]] at run
  | error sig => exact prior

/-- A postcondition can forget details of a run. -/
theorem RunsAs.weaken {α : Type} {x : EvalM α} {m : Machine} {q post : α → Machine → Prop}
    (run : RunsAs x m q) (imp : ∀ a s, q a s → post a s) : RunsAs x m post := by
  intro depth writable
  have prior := run depth writable
  generalize x.solo {m with depth, deferred := []} = res at prior ⊢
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
    generalize x.solo {m with depth := depth - levels, deferred := []} = res at prior ⊢
    obtain ⟨r, s⟩ := res
    cases r with
    | ok a =>
      obtain ⟨same, ok⟩ := prior
      change (s.depth + levels = depth ∧ s.deferred = [] ∧ Writable s) ∧ post a {s with depth := m.depth, deferred := m.deferred}
      exact ⟨⟨by omega, same.2⟩, ok⟩
    | error sig => exact prior

/-- A read-only computation leaves the machine as it was. -/
theorem ReadOnly.runs {α : Type} {x : EvalM α} {m : Machine} {a : α} (read : ReadOnly x m a) :
    RunsAs x m (fun b s => b = a ∧ s = m) := by
  intro depth writable
  rcases read depth (by rw [writable.2.1]) with ok | err
  · rw [ok]
    exact ⟨⟨rfl, rfl, writable⟩, rfl, rfl⟩
  · generalize x.solo {m with depth, deferred := []} = res at err ⊢
    obtain ⟨signal, state⟩ := res
    change signal = _ at err
    rw [err]
    exact ⟨trivial, False.elim⟩

/-- A read-only computation that also meets a postcondition gives its value,
which meets the postcondition in the machine as it was. -/
theorem ReadOnly.also {α : Type} {x : EvalM α} {m : Machine} {a : α} {post : α → Array Value → Prop}
    (read : ReadOnly x m a) (exec : Executes x m post) :
    RunsAs x m (fun b s => b = a ∧ s = m ∧ post b s.store) := by
  intro depth writable
  have run := exec depth writable
  rcases read depth (by rw [writable.2.1]) with ok | err
  · rw [ok] at run ⊢
    exact ⟨⟨rfl, rfl, writable⟩, rfl, rfl, run.2⟩
  · generalize x.solo {m with depth, deferred := []} = res at err ⊢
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
  generalize x.solo {m with depth, deferred := []} = res at prior ⊢
  obtain ⟨r, s⟩ := res
  cases r with
  | ok a => exact prior
  | error sig => exact prior

/-- A run described by its store is described by its machine. -/
theorem Executes.runs {α : Type} {x : EvalM α} {m : Machine} {post : α → Array Value → Prop}
    (exec : Executes x m post) : RunsAs x m fun a s => post a s.store := by
  intro depth writable
  have prior := exec depth writable
  generalize x.solo {m with depth, deferred := []} = res at prior ⊢
  obtain ⟨r, s⟩ := res
  cases r with
  | ok a => exact prior
  | error sig => exact prior

/-- Releasing temporaries when a run raises changes nothing in a run that
raises no error. -/
theorem RunsAs.releasing {α : Type} {x : EvalM α} {release : EvalM Unit} {m : Machine} {post : α → Machine → Prop}
    (run : RunsAs x m post) : RunsAs (releasing release x) m post := by
  intro depth writable
  unfold Interp.releasing
  rw [runReadBind]
  change RunEnd m depth post ((tryCatch x _ : EvalM α).solo {m with depth, deferred := []})
  rw [runTryCatch]
  case exits => exact fun _ => rfl
  have prior := run depth writable
  generalize x.solo {m with depth, deferred := []} = res at prior ⊢
  obtain ⟨r, s⟩ := res
  cases r with
  | ok a => exact prior
  | error sig =>
    cases sig with
    | raised e => exact prior.1.elim
    | _ => exact prior

end MojoGrimoire.Soundness
