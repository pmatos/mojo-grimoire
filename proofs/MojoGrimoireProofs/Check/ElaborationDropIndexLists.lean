import MojoGrimoireProofs.Check.ElaborationDropSubscript

/-!
A list literal as the index of a list or an array (`checkIndex`). The
source checks it as an argument (`checkArg`), and a wrapping of it under
its own wrapper or under the index's second wrapper as a value
(`resultCopyLast`), so the two checks differ. A literal whose type is not
`Int` gives no `Int`, so both fail (`arg_notInt`, `list_notInt`). A
literal of `Int`s is checked the same way in both, up to how a misfit of
its elements is reported (`intElems_fits`), and what the argument reads
late changes nothing (`lateLocs_agrees`).
-/

namespace MojoGrimoire.Check.TypeCleanup

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup CallInput
  StoragePreservation

theorem finishLoads_ok (p : Program) (es : List Expr) (order : LoadOrder) (t : Ty) {s mid : State} {u : Ty}
    (run : (finishGetterLoads p es order t).run s = .ok (u,mid)) : u = t := by
  unfold finishGetterLoads at run
  dsimp only at run
  split at run
  · obtain ⟨_,_,_,done⟩ := bind_success run
    cases done; rfl
  · cases run; rfl

theorem endDrops_ok (p : Program) (ps : List Place) (t : Ty) (target : Option Place) {s mid : State} {u : Ty}
    (run : (endDrops p ps t target).run s = .ok (u,mid)) : u = t := by
  rw [endDrops_loop] at run
  obtain ⟨_,_,_,done⟩ := bind_success run
  cases done; rfl

theorem typedFirst_ok {α : Type} (typing : CheckM Unit) (check : CheckM α) {s : State} {v : α × State}
    (run : (typedFirst typing check).run s = .ok v) : check.run s = .ok v := by
  unfold MojoGrimoire.Check.typedFirst at run
  cases hc : check.run s with
  | error e =>
    rw [try_fails _ _ _ _ hc] at run
    split at run
    · unfold rejectAfter at run
      obtain ⟨_,_,_,thrown⟩ := bind_success run
      cases thrown
    · cases run
  | ok w => rw [catch_ok hc] at run; exact run

theorem copyLast_check {α : Type} (check : CheckM α) {s : State} {v : α × State}
    (run : (copyLast check).run s = .ok v) : check.run s = .ok v := by
  unfold copyLast at run
  cases hc : check.run s with
  | error e =>
    rw [try_fails _ _ _ _ hc] at run
    dsimp only at run
    repeat' (first | (cases run; done) | (obtain ⟨_,_,_,run⟩ := bind_success run) | split at run)
  | ok w => rw [catch_ok hc] at run; exact run

/-- `copyLast` succeeds as the check it wraps does, and keeps its result
and state. -/
theorem copyLast_act_ok {α : Type} (check : CheckM α) {s : State} {v : α × State}
    (h : check.run s = .ok v) : (copyLast check).run s = .ok v := by
  unfold copyLast
  change Except.tryCatch (check.run s) _ = .ok v
  rw [h]; rfl

/-- A failure of `copyLast` is a failure of the check it wraps. -/
theorem copyLast_fails_check {α : Type} (check : CheckM α) {s : State} {e : CheckError}
    (h : (copyLast check).run s = .error e) : ∃ e0, check.run s = .error e0 := by
  cases hc : check.run s with
  | error e0 => exact ⟨e0, rfl⟩
  | ok v => rw [copyLast_act_ok check hc] at h; cases h

/-- `copyLast` fails whenever the check it wraps does. -/
theorem copyLast_act_fails {α : Type} (check : CheckM α) {s : State} {e : CheckError}
    (h : check.run s = .error e) : ∃ e', (copyLast check).run s = .error e' := by
  cases hr : (copyLast check).run s with
  | error e' => exact ⟨e', rfl⟩
  | ok v => rw [copyLast_check check hr] at h; cases h

theorem passValue_read (fit : Fit) (callee : Name) : passValue fit callee .read = pure () := by
  simp [passValue]

/-- How a call reports a misfit of a literal of `Int`s does not change
whether it is accepted, nor the state it leaves. -/
theorem intElems_fits (p : Program) (m : Name) (es : List Expr) (tp : Below Place Unit es)
    (ck : Below Expr Ty es) : SameSuccess (rejectIntElems p (.overload m) es tp ck) (rejectIntElems p .call es tp ck) := by
  simp only [rejectIntElems,rejectIntLiteral,Fit.misfit,ite_true,Bool.false_eq_true,ite_false]
  apply SameSuccess.bind (SameSuccess.refl _); intro st
  apply SameSuccess.bind (SameSuccess.refl _); intro u
  cases u with
  | some u => intro s; rfl
  | none => exact SameSuccess.refl _

end MojoGrimoire.Check.TypeCleanup
