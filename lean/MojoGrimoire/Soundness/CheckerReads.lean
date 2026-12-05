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

/-- A check whose second step never succeeds, from any state, never
succeeds, whatever its first step does. -/
theorem afterAny {α β : Type} {x : CheckM α} {f : α → CheckM β} {s} {P : β → Prop}
    (k : ∀ a st, CheckReads (f a) st (fun _ => False)) : CheckReads (x >>= f) s P := by
  intro b s' ok
  change (x s).bind _ = _ at ok
  cases hx : x s with
  | error err => simp [hx, Except.bind] at ok
  | ok pair =>
    obtain ⟨a, sa⟩ := pair
    exact (k a sa b s' (by simpa [hx, Except.bind, StateT.run] using ok)).2.elim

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

/-- The retry of `copyLast` after an implicit copy never succeeds: it reruns
the check only to report what else it rejects, then fails. -/
theorem copyLastRetry {α : Type} (x : CheckM α) (err : CheckError) (s : Check.State) :
    CheckReads (do
      unless err matches .implicitCopy _ do throw err
      modify ({ · with copyChecks := false })
      discard x
      throw err : CheckM α) s (fun _ => False) := by
  repeat' first | exact fail _ | (apply afterAny; intro _ _) | split

theorem copyLast {α : Type} {x : CheckM α} {s} {P} (h : CheckReads x s P) :
    CheckReads (Check.copyLast x) s P :=
  catchAll h fun err => (copyLastRetry x err s).weaken fun _ f => f.elim

/-- A loop whose body only reads leaves the state unchanged. -/
theorem forIn_unit {α : Type} {s : Check.State} (xs : List α)
    (f : α → PUnit → CheckM (ForInStep PUnit))
    (h : ∀ x ∈ xs, CheckReads (f x PUnit.unit) s (fun _ => True)) :
    CheckReads (forIn xs PUnit.unit f) s (fun _ => True) := by
  induction xs with
  | nil => exact CheckReads.pure _ trivial
  | cons x rest ih =>
    rw [List.forIn_cons]
    apply CheckReads.bind (h x (.head _))
    intro step _
    cases step with
    | done => exact CheckReads.pure _ trivial
    | yield b => exact ih (fun y mem => h y (.tail _ mem))

end CheckReads

/-- Every successful run of the check `x` from the state `s` gives a result
and a state that satisfy `Q`. -/
def CheckDoes {α : Type} (x : CheckM α) (s : Check.State) (Q : α → Check.State → Prop) : Prop :=
  ∀ a s', x.run s = .ok (a, s') → Q a s'

namespace CheckDoes

/-- A check that only reads satisfies what it gives at the state it starts from. -/
theorem ofReads {α : Type} {x : CheckM α} {s} {P : α → Prop} {Q : α → Check.State → Prop}
    (h : CheckReads x s P) (k : ∀ a, P a → Q a s) : CheckDoes x s Q := by
  intro a s' ok
  obtain ⟨rfl, p⟩ := h a s' ok
  exact k a p

/-- Two checks in sequence satisfy what the second gives from every result
and state of the first. -/
theorem bind {α β : Type} {x : CheckM α} {f : α → CheckM β} {s} {Q R}
    (h : CheckDoes x s Q) (k : ∀ a mid, Q a mid → CheckDoes (f a) mid R) :
    CheckDoes (x >>= f) s R := by
  intro b s' ok
  change (x s).bind _ = _ at ok
  cases hx : x s with
  | error err => simp [hx, Except.bind] at ok
  | ok pair =>
    obtain ⟨a, mid⟩ := pair
    exact k a mid (h a mid hx) b s' (by simpa [hx, Except.bind, StateT.run] using ok)

/-- A check with a handler for its errors satisfies what both the check and
every run of the handler from the starting state give. -/
theorem catchAll {α : Type} {x : CheckM α} {s} {handler : CheckError → CheckM α} {Q}
    (h : CheckDoes x s Q) (k : ∀ e, CheckDoes (handler e) s Q) :
    CheckDoes (tryCatch x handler) s Q := by
  intro a s' ok
  change Except.tryCatch (x s) (fun e => handler e s) = _ at ok
  cases hx : x s with
  | ok pair => rw [hx, Except.tryCatch] at ok; cases ok; exact h _ _ hx
  | error e => apply k e _ _; simpa [hx, Except.tryCatch, StateT.run] using ok

/-- A check that never succeeds satisfies every postcondition. -/
theorem never {α : Type} {x : CheckM α} {s} {Q : α → Check.State → Prop}
    (h : CheckReads x s (fun _ => False)) : CheckDoes x s Q :=
  ofReads h fun _ f => f.elim

/-- A check that copies last satisfies what the check gives: the retry
after an implicit copy never succeeds. -/
theorem copyLast {α : Type} {x : CheckM α} {s} {Q} (h : CheckDoes x s Q) :
    CheckDoes (Check.copyLast x) s Q :=
  catchAll h fun err => never (CheckReads.copyLastRetry x err s)

end CheckDoes

end MojoGrimoire.Soundness
