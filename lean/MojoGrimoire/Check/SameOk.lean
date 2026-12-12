import MojoGrimoire.Check.CallCases

/-!
Two checks agree on successes when they accept the same inputs and
produce the same results and states. Sequencing preserves agreement,
as does adding an error handler that always fails.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The checks `x` and `y` succeed from the same states, with the same
results and states. -/
def SameOk {α : Type} (x y : CheckM α) : Prop :=
  ∀ s v, x.run s = .ok v ↔ y.run s = .ok v

theorem SameOk.refl {α : Type} (x : CheckM α) : SameOk x x := fun _ _ => Iff.rfl

theorem SameOk.symm {α : Type} {x y : CheckM α} (h : SameOk x y) : SameOk y x :=
  fun s v => (h s v).symm

theorem SameOk.trans {α : Type} {x y z : CheckM α} (h : SameOk x y) (h' : SameOk y z) :
    SameOk x z :=
  fun s v => (h s v).trans (h' s v)

/-- Two checks that agree fail from the same states. -/
theorem SameOk.fails {α : Type} {x y : CheckM α} (h : SameOk x y) {s : State} {e : CheckError}
    (fail : x.run s = .error e) : ∃ e', y.run s = .error e' := by
  cases hy : y.run s with
  | error e' => exact ⟨e', rfl⟩
  | ok v => rw [(h s v).mpr hy] at fail; cases fail

theorem SameOk.bind {α β : Type} {x x' : CheckM α} {f f' : α → CheckM β} (h : SameOk x x')
    (hf : ∀ a, SameOk (f a) (f' a)) : SameOk (x >>= f) (x' >>= f') := by
  intro s v
  simp only [StateT.run_bind]
  cases hx : x.run s with
  | error e =>
    obtain ⟨e', hx'⟩ := h.fails hx
    rw [hx']
    exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | ok p =>
    rw [(h s p).mp hx]
    exact hf p.1 p.2 v

/-- A throw never succeeds. -/
theorem throw_never {β : Type} (e : CheckError) (s : State) (v : β × State) :
    (throw e : CheckM β).run s ≠ .ok v := nofun

/-- A check followed by one that never succeeds never succeeds. -/
theorem bind_never {α β : Type} (x : CheckM α) {f : α → CheckM β}
    (h : ∀ a s v, (f a).run s ≠ .ok v) (s : State) (v : β × State) : (x >>= f).run s ≠ .ok v := by
  intro ok
  rw [StateT.run_bind] at ok
  cases hx : x.run s with
  | error e => rw [hx] at ok; cases ok
  | ok p => rw [hx] at ok; exact h p.1 p.2 v ok

/-- A check under a handler that never succeeds succeeds as the check does. -/
theorem tryCatch_agrees {α : Type} (x : CheckM α) (h : CheckError → CheckM α)
    (never : ∀ e s v, (h e).run s ≠ .ok v) : SameOk (tryCatch x h) x := by
  intro s v
  show tryCatch (x.run s) (fun e => (h e).run s) = _ ↔ _
  cases hx : x.run s with
  | error e => exact ⟨fun ok => absurd ok (never e s v), fun h => (by cases h)⟩
  | ok p => exact Iff.rfl

end MojoGrimoire.Check
