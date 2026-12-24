import MojoGrimoireProofs.Soundness.CheckerReads
import MojoGrimoireProofs.Check.StateReads
import MojoGrimoireProofs.Check.PlaceCases

/-!
How the check of a call reads a place that it passes. The checker looks first
for pointers in the place's type, whose targets have rules of their own. A
parameter of the fragments holds no pointer, so an argument that holds one is
rejected, and any other argument is read as its place is.
-/

namespace MojoGrimoire.Soundness

open MojoGrimoire.Core MojoGrimoire.Check

namespace ScalarCheck

/-- An argument that is read and then accepted for a type without pointers is
checked as a read of its place is. -/
theorem passedReads {α : Type} {prog : Program} {callee : Name} {p : Place} {next : Ty → CheckM α} {s : Check.State}
    {Q : α → Prop} (fails : ∀ t s r, holdsPointer t = true → (next t).run s ≠ .ok r)
    (read : CheckReads (readPlace prog p >>= next) s Q) : CheckReads (readPassed prog callee p >>= next) s Q :=
  fun c a s' ok => read c a s' (Check.readPassed_ok fails ok)

/-- What follows a failing check does not run. -/
theorem failsFirst {α β : Type} {x : CheckM α} {next : α → CheckM β} (fails : ∀ s r, x.run s ≠ .ok r) (s : Check.State)
    (r : β × Check.State) : (x >>= next).run s ≠ .ok r := fun ok => by
  obtain ⟨_, _, first, _⟩ := Check.CallInput.bind_success ok
  exact fails _ _ first

theorem failsNext {α β : Type} {x : CheckM α} {next : α → CheckM β} (fails : ∀ a s r, (next a).run s ≠ .ok r)
    (s : Check.State) (r : β × Check.State) : (x >>= next).run s ≠ .ok r := fun ok => by
  obtain ⟨_, _, _, rest⟩ := Check.CallInput.bind_success ok
  exact fails _ _ _ rest

/-- The same, with the check of the indices in the place before it, as the
place used by reference has. -/
theorem passedPlace {α : Type} {prog : Program} {callee : Name} {p : Place} {next : Ty → CheckM α} {s : Check.State}
    {Q : α → Prop} (fails : ∀ t s r, holdsPointer t = true → (next t).run s ≠ .ok r)
    (read : CheckReads (checkExprAs prog true (.place p) >>= next) s Q) :
    CheckReads (do checkIndices prog p; let t ← readPassed prog callee p; next t) s Q := by
  rw [Check.checkExprAs_place, Check.usePlace_true, bind_assoc] at read
  intro c a s' ok
  obtain ⟨_, _, indices, rest⟩ := Check.CallInput.bind_success ok
  exact read c a s' (by rw [StateT.run_bind, indices]; exact Check.readPassed_ok fails rest)

end ScalarCheck

end MojoGrimoire.Soundness
