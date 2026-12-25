import MojoGrimoireProofs.Soundness.CheckerReads
import MojoGrimoireProofs.Check.StateReads
import MojoGrimoireProofs.Check.PlaceCases

/-!
How the check of a call reads a place that it passes. The checker looks first
for pointers in the place's type, whose targets have rules of their own. A
parameter of the fragments holds no pointer, so an argument that holds one is
rejected by a parameter that is no struct. No variable of the fragments and no
field of their structs holds a pointer, so what a struct parameter takes holds
none either. Any argument without pointers is read as its place is.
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

/-- The indices in the place `p` check without effect, and its type holds no
pointer. -/
def PlainPlace (prog : Program) (s : Check.State) (p : Place) : Prop :=
  CheckReads (checkIndices prog p) s (fun _ => True) ∧
    CheckReads (Check.placeTy prog p) s (fun t => holdsPointer t = false)

/-- A place without pointers is read as itself. -/
theorem readPassed_known {prog : Program} {p : Place} {s : Check.State}
    (plain : CheckReads (Check.placeTy prog p) s (fun t => holdsPointer t = false)) (callee : Name) (c : _)
    {r : Ty × Check.State} (ok : (readPassed prog callee p).run {s with changes := c} = .ok r) :
    (readPlace prog p).run {s with changes := c} = .ok r := by
  have whole := ok
  unfold readPassed at ok
  obtain ⟨t, mid, typed, -⟩ := Check.CallInput.bind_success (value := r.1) (out := r.2) ok
  have none := (plain c t mid typed).2
  cases Check.CallInput.type_readonly prog p _ mid t typed
  rwa [Check.readPassed_plain prog callee typed none] at whole

/-- What `passedReads` says holds too of a place that is known to hold no pointer. -/
theorem passedKnown {α : Type} {prog : Program} {callee : Name} {p : Place} {next : Ty → CheckM α} {s : Check.State}
    {Q : α → Prop} (known : (∀ t s r, holdsPointer t = true → (next t).run s ≠ .ok r) ∨ PlainPlace prog s p)
    (read : CheckReads (readPlace prog p >>= next) s Q) : CheckReads (readPassed prog callee p >>= next) s Q := by
  refine known.elim (passedReads · read) fun plain c a s' ok => ?_
  obtain ⟨t, mid, passed, rest⟩ := Check.CallInput.bind_success ok
  exact read c a s' (by rw [StateT.run_bind, readPassed_known plain.2 callee c passed]; exact rest)

/-- What `passedPlace` says holds too of a place that is known to hold no pointer. -/
theorem passedPlaceKnown {α : Type} {prog : Program} {callee : Name} {p : Place} {next : Ty → CheckM α}
    {s : Check.State} {Q : α → Prop}
    (known : (∀ t s r, holdsPointer t = true → (next t).run s ≠ .ok r) ∨ PlainPlace prog s p)
    (read : CheckReads (checkExprAs prog true (.place p) >>= next) s Q) :
    CheckReads (do checkIndices prog p; let t ← readPassed prog callee p; next t) s Q := by
  refine known.elim (passedPlace · read) fun plain => ?_
  rw [Check.checkExprAs_place, Check.usePlace_true, bind_assoc] at read
  intro c a s' ok
  obtain ⟨_, mid, indices, rest⟩ := Check.CallInput.bind_success ok
  have same := (plain.1 c _ mid indices).1
  obtain ⟨t, out, passed, rest⟩ := Check.CallInput.bind_success rest
  rw [same] at passed
  exact read c a s' (by
    rw [StateT.run_bind, indices, same]
    change ((readPlace prog p >>= next).run _) = _
    rw [StateT.run_bind, readPassed_known plain.2 callee _ passed]
    exact rest)

end ScalarCheck

end MojoGrimoire.Soundness
