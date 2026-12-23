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

/-- The end of a run started at the stack depth `depth`, described from
the depth `start`: a successful run gives back every level it took, and
meets `post` on its result and the machine it leaves, at the depth
`start`; running out of fuel or stack, or an index out of bounds, meets
every postcondition. -/
def RunEnd {α : Type} (start depth : Nat) (post : α → Machine → Prop) :
    Except Signal α × Machine → Prop
  | (.ok a, s) => s.depth = depth ∧ post a {s with depth := start}
  | (.error (.error .outOfFuel), _) | (.error (.error .indexOutOfBounds), _) => True
  | (.error _, _) => False

/-- The computation `act`, run from the machine `m` at any stack depth,
meets `post` on its result and on the machine it leaves, or runs out of
fuel or stack, or stops at an index out of bounds. -/
def RunsAs {α : Type} (act : EvalM α) (m : Machine) (post : α → Machine → Prop) : Prop :=
  ∀ depth, RunEnd m.depth depth post (act.run {m with depth})

/-- A value given at once meets the postcondition that holds of it. -/
theorem RunsAs.pure {α : Type} {a : α} {m : Machine} {post : α → Machine → Prop} (h : post a m) :
    RunsAs (pure a) m post := fun _ => ⟨rfl, h⟩

/-- A read-only computation leaves the machine as it was. -/
theorem ReadOnly.runs {α : Type} {x : EvalM α} {m : Machine} {a : α} (read : ReadOnly x m a) :
    RunsAs x m (fun b s => b = a ∧ s = m) := by
  intro depth
  rcases read depth with ok | err
  · rw [ok]
    exact ⟨rfl, rfl, rfl⟩
  · generalize x.run {m with depth} = res at err ⊢
    obtain ⟨signal, state⟩ := res
    change signal = _ at err
    rw [err]
    trivial

end MojoGrimoire.Soundness
