import MojoGrimoireProofs.Check.ElaborationCallArguments

/-!
Successful call validation keeps the original parameter matching action.
The alternate type and copy diagnostics only affect rejected calls.
Location collection, receiver selection and name probes leave the state intact.
-/

namespace MojoGrimoire.Check.CallInput

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup CallBorrow CallLive

theorem no_reject_after {α} (typing : CheckM Unit) (err : CheckError) (s out : State) (a : α) :
    (rejectAfter typing err).run s ≠ .ok (a,out) := by
  intro done
  unfold rejectAfter at done
  obtain ⟨_,_,_,bad⟩ := bind_success done
  contradiction

theorem typed_first_ok {α} (typing : CheckM Unit) (act : CheckM α) (s out : State) (a : α)
    (ok : (typedFirst typing act).run s = .ok (a,out)) : act.run s = .ok (a,out) := by
  unfold typedFirst at ok
  cases h : act.run s with
  | ok pair =>
    change Except.tryCatch (act.run s) _ = _ at ok
    rw [h] at ok; exact ok
  | error err =>
    change Except.tryCatch (act.run s) _ = _ at ok
    rw [h] at ok
    change (if err.phase == .type then rejectAfter typing err else throw err : CheckM α).run s = _ at ok
    split at ok
    · exact False.elim (no_reject_after typing err s out a ok)
    · contradiction

theorem exclusive_state (locs seen : List PassedLoc) : ReadOnly (checkExclusive.go locs seen) := by
  induction locs generalizing seen with
  | nil => exact Preserves.pure ()
  | cons l rest ih =>
    rw [checkExclusive.go]
    split
    · intro s t a bad; contradiction
    · exact ih _

/-- Whether a place is reached through a reference reads the state. -/
theorem throughTemp_readonly (q : Place) : ReadOnly (throughTemp q) := by
  unfold throughTemp
  exact Preserves.get.bind fun _ => Preserves.pure _

/-- Whether a place is reached through a reference reads the state, and
gives an answer. -/
theorem throughTemp_run (q : Place) (s : State) :
    (throughTemp q).run s = .ok (((s.vars.find? (·.name == (splitPlace q).1)).any
      (·.access matches .alias _ _ _ true)), s) := rfl

theorem readonly_try {α} {act : CheckM α} {handler : CheckError → CheckM α}
    (body : ReadOnly act) (caught : ∀ e, ReadOnly (handler e)) : ReadOnly (tryCatch act handler) := by
  intro s out a run
  change Except.tryCatch (act.run s) (fun e => (handler e).run s) = _ at run
  cases h : act.run s with
  | ok pair =>
    rw [h] at run
    cases run
    exact body s _ _ h
  | error e =>
    rw [h] at run
    exact caught e s out a run

theorem readonly_mapM {α β} (f : α → CheckM β) (each : ∀ a, ReadOnly (f a)) :
    ∀ xs : List α, ReadOnly (xs.mapM f)
  | [] => Preserves.pure _
  | a :: as => by
    rw [List.mapM_cons]
    exact (each a).bind fun _ => (readonly_mapM f each as).bind fun _ => Preserves.pure _

theorem reject_called_state (p : Program) (f : Name) (typing : CheckM Unit) :
    ReadOnly (rejectCalledVar p f typing) := by
  unfold rejectCalledVar
  apply (Preserves.get.bind (fun _ => Preserves.pure _)).bind
  intro var
  unfold rejectMisfit
  split
  · intro s t a bad; exact False.elim (no_reject_after _ _ _ _ _ bad)
  · exact Preserves.pure _

theorem resolve_callee_state (p : Program) (f : Name) (recv : CheckM Unit) :
    ReadOnly (resolveCallee p f recv) := by
  unfold resolveCallee findVar
  apply (Preserves.get.bind (fun _ => Preserves.pure _)).bind
  intro v
  split
  · apply Preserves.get.bind
    intro _
    split
    · intro s out a run
      obtain ⟨_, _, _, right⟩ := bind_success run
      cases right
    · exact Preserves.pure _
  · exact Preserves.pure _

theorem type_first_state (p : Program) (f : Name) (recv : CheckM Unit) (rs : List (Expr × CheckM Ty)) :
    ReadOnly (typeFirst p f recv rs) := by
  intro s t x h
  unfold typeFirst at h
  obtain ⟨initial,atStart,original,later⟩ := bind_success h
  change Except.ok (ε := CheckError) (s,s) = .ok (initial,atStart) at original
  cases original
  split at later
  · obtain ⟨_,_,_,last⟩ := bind_success later
    cases last; rfl
  · split at later
    · obtain ⟨_,_,_,last⟩ := bind_success later
      cases last; rfl
    · cases later; rfl

end MojoGrimoire.Check.CallInput
