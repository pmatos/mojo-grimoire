import MojoGrimoire.Check.Expr

/-! Successful scalar checks inspect the current frame. The type checker
may reject an expression at an earlier diagnostic, but a successful
read-only check carries both its result and the original frame. -/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

/-- All successful runs from this state satisfy the postcondition without
changing the frame. An error needs no recovery in a soundness proof. -/
def CheckReads {α : Type} (x : CheckM α) (s : Check.State) (post : α → Prop) : Prop :=
  ∀ a s', x.run s = .ok (a, s') → s' = s ∧ post a

namespace CheckReads

theorem pure {α : Type} {post : α → Prop} {a : α} (s : Check.State) (p : post a) :
    CheckReads (Pure.pure a) s post := by
  intro b s' h
  change Except.ok (ε := CheckError) (a, s) = .ok (b, s') at h
  cases h
  exact ⟨rfl, p⟩

theorem bind {α β : Type} {x : CheckM α} {f : α → CheckM β} {s} {P Q}
    (h : CheckReads x s P) (k : ∀ a, P a → CheckReads (f a) s Q) :
    CheckReads (x >>= f) s Q := by
  intro b s' ok
  change (x s).bind _ = _ at ok
  cases hx : x s with
  | error err => simp [hx, Except.bind] at ok
  | ok pair =>
    obtain ⟨a, sa⟩ := pair
    obtain ⟨rfl, ha⟩ := h a sa hx
    apply k a ha b s'
    simpa [hx, Except.bind, StateT.run] using ok

theorem fail {α : Type} {s} {post : α → Prop} (err : CheckError) :
    CheckReads (throw err) s post := by
  intro a s' h
  contradiction

theorem get (s : Check.State) : CheckReads get s (· = s) := by
  intro a s' ok
  change Except.ok (ε := CheckError) (s,s) = .ok (a,s') at ok
  cases ok
  exact ⟨rfl, rfl⟩

theorem lift {α : Type} (s : Check.State) (r : Except CheckError α) :
    CheckReads (Check.lift r) s (fun a => r = .ok a) := by
  cases r with
  | ok a => exact pure s rfl
  | error e => exact fail e

theorem weaken {α : Type} {x : CheckM α} {s} {P Q : α → Prop}
    (h : CheckReads x s P) (k : ∀ a, P a → Q a) : CheckReads x s Q := by
  intro a s' ok
  obtain ⟨state, p⟩ := h a s' ok
  exact ⟨state, k a p⟩

theorem catchAll {α : Type} {x : CheckM α} {s} {handler : CheckError → CheckM α} {P}
    (h : CheckReads x s P) (k : ∀ e, CheckReads (handler e) s P) :
    CheckReads (tryCatch x handler) s P := by
  intro a s' ok
  change Except.tryCatch (x s) (fun e => handler e s) = _ at ok
  cases hx : x s with
  | ok pair => rw [hx, Except.tryCatch] at ok; cases ok; exact h _ _ hx
  | error e => apply k e _ _; simpa [hx, Except.tryCatch, StateT.run] using ok

theorem rejectAfter {α : Type} (x : CheckM Unit) (err : CheckError) {s} {P : α → Prop} :
    CheckReads (Check.rejectAfter x err) s P := by
  intro a s' h
  change ((inTypePhase x) s).bind _ = _ at h
  cases hx : inTypePhase x s with
  | ok pair => cases pair; simp [hx, Except.bind] at h; contradiction
  | error e => simp [hx, Except.bind] at h

theorem rejectMisfit (misfit : Option CheckError) (x : CheckM Unit) (s : Check.State) :
    CheckReads (Check.rejectMisfit misfit x) s (fun _ => True) := by
  cases misfit with
  | none => exact pure s trivial
  | some e => exact rejectAfter x e

theorem typedFirst {α : Type} {x : CheckM α} {s} {P} (pre : CheckM Unit)
    (h : CheckReads x s P) : CheckReads (Check.typedFirst pre x) s P := by
  apply catchAll h
  intro e
  split
  · exact rejectAfter pre e
  · exact fail e

theorem rejectFolded (s : Check.State) : CheckReads Check.rejectFolded s (fun _ => True) := by
  unfold Check.rejectFolded
  apply bind (get s)
  rintro _ rfl
  split
  · exact fail _
  · exact pure _ trivial

end CheckReads
end MojoGrimoire.Soundness
