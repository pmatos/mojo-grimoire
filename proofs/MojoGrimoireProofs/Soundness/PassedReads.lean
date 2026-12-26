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
  rw [Check.checkExprAs_placeRef, bind_assoc] at read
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
  rw [Check.checkExprAs_placeRef, bind_assoc] at read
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

/-- An argument that is copied and then accepted for a type without pointers, or is known to hold none, is
checked as an expression of its place is: its copy changes nothing. -/
theorem copiedKnown {α : Type} {prog : Program} {p : Place} {next : Ty → CheckM α} {s : Check.State} {Q : α → Prop}
    (known : (∀ t s r, holdsPointer t = true → (next t).run s ≠ .ok r) ∨ PlainPlace prog s p)
    (read : CheckReads (checkExprAs prog false (.place p) >>= next) s Q) :
    CheckReads (do checkIndices prog p; let t ← copyPlace prog p; next t) s Q := by
  intro c a s' ok
  obtain ⟨_, mid, indices, rest⟩ := Check.CallInput.bind_success ok
  obtain ⟨t, out, copied, rest⟩ := Check.CallInput.bind_success rest
  have none : holdsPointer t = false := by
    rcases known with fails | plain
    · cases h : holdsPointer t with
      | false => rfl
      | true => exact absurd rest (fails t out (a, s') h)
    · have same := (plain.1 c _ mid indices).1
      rw [Check.copyPlace_eq, Check.readPlace_eq] at copied
      obtain ⟨u, _, first, last⟩ := Check.CallInput.bind_success copied
      obtain ⟨_, _, _, last⟩ := Check.CallInput.bind_success last
      cases last
      obtain ⟨_, _, typed, last⟩ := Check.CallInput.bind_success first
      obtain ⟨_, _, _, last⟩ := Check.CallInput.bind_success last
      obtain ⟨_, _, _, last⟩ := Check.CallInput.bind_success last
      cases last
      rw [same] at typed
      exact (plain.2 _ _ _ typed).2
  refine read c a s' ?_
  rw [Check.checkExprAs_place, bind_assoc, StateT.run_bind, indices, Check.usePlace_false]
  change (((copyPlace prog p >>= fun u => reachWhen prog (.place p) u (!false && copyCalls prog ·)) >>= next).run mid) = _
  rw [bind_assoc, StateT.run_bind, copied]
  change ((reachWhen prog (.place p) t (!false && copyCalls prog ·) >>= next).run out) = _
  rw [Check.reachWhen_copy prog none]
  exact rest

/-- Checking a place of a type without pointers reads the state when checking its indices and reading or
copying it do. -/
theorem placeUse {prog : Program} {p : Place} {s : Check.State} {asRef : Bool} {Q : Ty → Prop}
    (indices : CheckReads (checkIndices prog p) s (fun _ => True)) (used : CheckReads (usePlace prog asRef p) s Q)
    (plain : ∀ t, Q t → holdsPointer t = false) (late : Bool) (target : Option Place) (arg : Bool) :
    CheckReads (checkExprAs prog asRef (.place p) late target arg) s Q := by
  rw [Check.checkExprAs_place]
  refine CheckReads.bind indices fun _ _ => CheckReads.bind used fun t typed => ?_
  rw [Check.reachWhen_copy prog (plain t typed)]
  exact CheckReads.pure _ typed

/-- Making a value of a type without pointers changes nothing through one. -/
theorem convertPointerReads {prog : Program} {t : Ty} (plain : holdsPointer t = false) (e : Expr) (s : Check.State) :
    CheckReads (convertPointer prog t e) s (fun _ => True) := by
  rw [Check.convertPointer_plain prog plain]
  exact CheckReads.pure _ trivial

end ScalarCheck

end MojoGrimoire.Soundness
