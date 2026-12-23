import MojoGrimoireProofs.Soundness.ScalarScope

/-!
Scalar branch and loop execution follows the Boolean value of the
condition, which may call a function and so overwrite the store. Each iteration starts with the loop head's invariant, runs
in its own local scope, and uses the remaining fuel for the next test;
no `break` or `continue` leaves it, so it always goes on to that test
(`Executes.iterate`).
Neither changes a cell that the outer variables do not name, and a
`return` inside either leaves it early.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

variable {prog : Program}

/-- A nested block returns to the incoming environment, with any changes
it made to the outer cells, when every function is safe to call with less
fuel. It finishes only if `live` holds, and returns a value of the type
`res`. -/
def RunsScope (prog : Program) (res : Ty) (before after : List VarState) (live : Bool)
    (body : List Stmt) : Prop :=
  ∀ fuel env m, SafeCalls prog fuel → ScalarFrame prog m.store before env →
    Executes (execBlock prog fuel false env body) m
      (fun _ store => live = true ∧ ScalarFrame prog store after env ∧ Confined env env m.store store)
      (ReturnPost prog res env m.store)

/-- Forget nested locals and any path information lost at the join. -/
theorem RunsBlock.scoped {prog res before after joined live body}
    (run : RunsBlock prog res before after live body)
    (join : ScalarWeaker (after.drop (after.length - before.length)) joined) :
    RunsScope prog res before joined live body := by
  intro fuel env m calls frame
  exact (run fuel env m calls frame).weaken fun _ _ done =>
    ⟨done.1, (done.2.exit frame).weaken join, done.2.confined.scope⟩

/-- A block that never finishes satisfies every description of its exit. -/
theorem RunsScope.dead {prog res before after body} (run : RunsScope prog res before after false body)
    (other : List VarState) (live : Bool) : RunsScope prog res before other live body := by
  intro fuel env m calls frame
  exact (run fuel env m calls frame).weaken fun _ _ done => nomatch done.1

/-- A value of the type `Bool` is a Boolean. -/
theorem ValueOf.bool {v : Value} (typed : ValueOf .bool v) : ∃ b, v = .bool b := by
  rcases typed with ⟨-, h⟩ | typed
  · cases h
  · cases typed with | bool b => exact ⟨b, rfl⟩

/-- Running a branch's block from the store a condition leaves keeps the
frame it started with, and the cells it was confined to. -/
theorem RunsScope.after {prog res before after live body} (run : RunsScope prog res before after live body)
    {fuel env} {m s : Machine} (calls : SafeCalls prog fuel) (frame : ScalarFrame prog m.store before env)
    (grown : Overwrites env m.store s.store) :
    Executes (execBlock prog fuel false env body) s
      (fun _ store => live = true ∧ ScalarFrame prog store after env ∧ Confined env env m.store store)
      (ReturnPost prog res env m.store) :=
  (run fuel env s calls (frame.overwrite grown)).mono
    (fun _ _ done => ⟨done.1, done.2.1, (Confined.ofOverwrites grown).trans done.2.2⟩)
    (fun _ _ ret => ⟨ret.1, (Confined.ofOverwrites grown).trans ret.2.1, ret.2.2⟩)

end MojoGrimoire.Soundness
