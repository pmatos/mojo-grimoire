import MojoGrimoire.Check.ElaborationCallArguments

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

theorem copy_last_ok {α} (act : CheckM α) (s out : State) (a : α)
    (ok : (copyLast act).run s = .ok (a,out)) : act.run s = .ok (a,out) := by
  unfold copyLast at ok
  cases h : act.run s with
  | ok pair =>
    change Except.tryCatch (act.run s) _ = _ at ok
    rw [h] at ok; exact ok
  | error err =>
    change Except.tryCatch (act.run s) _ = _ at ok
    rw [h] at ok
    simp only [Except.tryCatch] at ok
    split at ok
    · obtain ⟨_,_,_,later⟩ := bind_success ok
      obtain ⟨_,_,_,bad⟩ := bind_success later
      contradiction
    · contradiction

theorem exclusive_state (locs seen : List PassedLoc) : ReadOnly (checkExclusive.go locs seen) := by
  induction locs generalizing seen with
  | nil => exact Preserves.pure ()
  | cons l rest ih =>
    rw [checkExclusive.go]
    split
    · intro s t a bad; contradiction
    · exact ih _

/-- The diagnostic retries and exclusivity checks of an accepted call preserve the original successful operand computation. -/
theorem order_ok {α} (typing : CheckM Unit) (arity : Option CheckError) (locs : List PassedLoc)
    (act : CheckM α) (s out : State) (a : α) (ok : (callOrder typing arity locs act).run s = .ok (a,out)) :
    act.run s = .ok (a,out) := by
  unfold callOrder at ok
  obtain ⟨r,mid,first,post⟩ := bind_success ok
  obtain ⟨_,u,exc,returned⟩ := bind_success post
  have stable : u = mid := exclusive_state locs [] mid u () exc
  subst u
  change Except.ok (ε := CheckError) (r,mid) = .ok (a,out) at returned
  injection returned with eq
  cases eq
  have base := typed_first_ok typing _ s out a first
  cases arity with
  | none => exact copy_last_ok act s out a base
  | some e => contradiction

theorem location_state (p : Program) (params : List Param) (xs : List Name) :
    ReadOnly (locationArgs p params (places xs)) := by
  induction params generalizing xs with
  | nil => exact Preserves.pure []
  | cons prm params ih =>
    cases xs with
    | nil => exact Preserves.pure []
    | cons x xs =>
      simp only [places,List.map_cons,locationArgs]
      apply (ih xs).bind; intro rest
      split
      · exact Preserves.pure _
      · intro s out res run
        simp [locOf,locOfAs,passedPlace,passedMutable,placeMutable,throughTransfer,throughTemp,mayChange,splitPlace] at run
        cases run; rfl

theorem inplace_state (f : Name) (xs : List Name) : ReadOnly (requireInPlace f (places xs)) := by
  cases xs with
  | nil => simp [requireInPlace,places]; exact Preserves.pure _
  | cons x xs =>
    cases h : inPlaceCallee f <;> simp [requireInPlace,places,h]
    · exact Preserves.pure _
    · exact readonly_mutable _ _

theorem reject_called_state (p : Program) (f : Name) (typing : CheckM Unit) :
    ReadOnly (rejectCalledVar p f typing) := by
  unfold rejectCalledVar
  apply (Preserves.get.bind (fun _ => Preserves.pure _)).bind
  intro var
  unfold rejectMisfit
  split
  · intro s t a bad; exact False.elim (no_reject_after _ _ _ _ _ bad)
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

theorem passed_state (mode : Conv) (x : Name) : ReadOnly (passedPlace mode (.var x)) := by
  intro s t a run
  simp [passedPlace,passedMutable,placeMutable,throughTransfer,throughTemp,mayChange,splitPlace] at run
  cases run; rfl

end MojoGrimoire.Check.CallInput
