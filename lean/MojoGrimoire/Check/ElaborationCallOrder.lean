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
  cases arity with
  | some e =>
    obtain ⟨_,_,bad,_⟩ := bind_success ok
    exact absurd bad (no_reject_after typing e s _ _)
  | none =>
    obtain ⟨_,_,nothing,ok⟩ := bind_success ok
    change Except.ok (ε := CheckError) ((),s) = _ at nothing
    cases nothing
    obtain ⟨r,mid,first,post⟩ := bind_success ok
    obtain ⟨_,u,exc,returned⟩ := bind_success post
    have stable : u = mid := exclusive_state locs [] mid u () exc
    subst u
    change Except.ok (ε := CheckError) (r,mid) = .ok (a,out) at returned
    injection returned with eq
    cases eq
    exact first

theorem type_readonly (p : Program) (q : Place) : ReadOnly (placeTy p q) := by
  match q with
  | .var x => exact (readonly_lookup _).bind fun _ => Preserves.pure _
  | .field q f =>
    rw [placeTy_field]
    exact Preserves.bind (fun s out a ok => rejectLackedMember_readOnly p q f s out a ok) fun _ =>
      (type_readonly p q).bind fun _ => Preserves.lift _
  | .index q _ => exact (type_readonly p q).bind fun _ => Preserves.lift _
  | .transferred q => exact type_readonly p q

/-- Deciding whether a place is the element of an `Int` reads the state,
and gives an answer. -/
theorem intElem_readonly (p : Program) (q : Place) (s : State) :
    ∃ b, (intElem p q).run s = .ok (b, s) := by
  cases q with
  | index b _ =>
    unfold intElem
    cases h : (placeTy p b).run s with
    | error e =>
      refine ⟨none, ?_⟩
      show Except.tryCatch ((placeTy p b >>= fun t => pure (some (t == .int))).run s) _ = _
      rw [StateT.run_bind, h]
      rfl
    | ok pair =>
      obtain ⟨t, mid⟩ := pair
      have same : mid = s := type_readonly p b s mid t h
      refine ⟨some (t == .int), ?_⟩
      show Except.tryCatch ((placeTy p b >>= fun t => pure (some (t == .int))).run s) _ = _
      rw [StateT.run_bind, h, same]
      rfl
  | var _ | field _ _ | transferred _ => exact ⟨some false, rfl⟩

/-- Deciding whether a place is the element of an `Int`, as a boolean,
reads the state, and gives an answer. -/
theorem intElemBool_readonly (p : Program) (q : Place) (s : State) :
    ∃ b, (intElemBool p q).run s = .ok (b, s) := by
  obtain ⟨o, h⟩ := intElem_readonly p q s
  refine ⟨o == some true, ?_⟩
  unfold intElemBool
  rw [StateT.run_bind, h]
  rfl

/-- Whether a place is reached through a reference reads the state. -/
theorem throughTemp_readonly (q : Place) : ReadOnly (throughTemp q) := by
  unfold throughTemp
  exact Preserves.get.bind fun _ => Preserves.pure _

/-- Deciding whether a place is the element of an `Int`, as a boolean,
reads the state. -/
theorem intElemBool_preserves (p : Program) (q : Place) : ReadOnly (intElemBool p q) := by
  intro s out b h
  obtain ⟨b', h'⟩ := intElemBool_readonly p q s
  rw [h'] at h
  cases h
  rfl

/-- A place that may point into a temporary at its root reads the state. -/
theorem tempOrigin_place (p : Program) (q : Place) : ReadOnly (tempOrigin p true (.place q)) := by
  unfold tempOrigin
  exact (throughTemp_readonly q).bind fun _ => (intElemBool_preserves p q).bind fun _ =>
    Preserves.pure _

/-- Whether a place is reached through a reference reads the state, and
gives an answer. -/
theorem throughTemp_run (q : Place) (s : State) :
    (throughTemp q).run s = .ok (((s.vars.find? (·.name == (splitPlace q).1)).any
      (·.access matches .alias _ _ _ true)), s) := rfl

/-- A place that may point into a temporary at its root reads the state,
and gives the answer `throughTemp` or the element test decide. -/
theorem tempOrigin_place_ok (p : Program) (q : Place) (s : State) :
    ∃ b1, (intElemBool p q).run s = .ok (b1, s) ∧
      (tempOrigin p true (.place q)).run s = .ok
        (((s.vars.find? (·.name == (splitPlace q).1)).any (·.access matches .alias _ _ _ true)) || b1, s) := by
  obtain ⟨b1, hb1⟩ := intElemBool_readonly p q s
  have hb1' : (intElemBool p q) s = .ok (b1, s) := hb1
  refine ⟨b1, hb1, ?_⟩
  unfold tempOrigin
  rw [StateT.run_bind, throughTemp_run]
  change StateT.run (intElemBool p q >>= fun b => pure
    (((s.vars.find? (·.name == (splitPlace q).1)).any (·.access matches .alias _ _ _ true)) || b)) s = _
  rw [StateT.run_bind, hb1]
  rfl

theorem shape_readonly (p : Program) (q : Place) : ReadOnly (shapeOf p q) := by
  match q with
  | .var _ => exact Preserves.pure _
  | .field q _ => exact (shape_readonly p q).bind fun _ => Preserves.pure _
  | .index q _ => exact (shape_readonly p q).bind fun _ => (type_readonly p q).bind fun _ => Preserves.pure _
  | .transferred q => exact shape_readonly p q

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

theorem operandTy_place_readonly (p : Program) (q : Place) :
    ReadOnly (operandTy p (.place q)) := by
  unfold operandTy
  simp only [operandTy.formTy]
  exact readonly_try ((type_readonly p q).bind fun _ => Preserves.pure _)
    (fun _ => Preserves.pure _)

theorem seqCallMisfit_places_readonly (p : Program) (t : Ty) (m : Name) (xs : List Name) :
    ReadOnly (seqCallMisfit p t m (places xs)) := by
  cases xs with
  | nil => unfold seqCallMisfit; simp [places]; exact Preserves.pure _
  | cons x rest =>
    cases rest with
    | nil =>
      unfold seqCallMisfit
      simp only [places,List.map_cons,List.map_nil]
      cases BinOp.ofMethod m
      · exact Preserves.pure _
      · exact (operandTy_place_readonly p (.var x)).bind fun _ => Preserves.pure _
    | cons y ys => unfold seqCallMisfit; simp [places]; exact Preserves.pure _

theorem shapes_readonly (p : Program) (qs : List Place) : ReadOnly (qs.mapM (placeShape p)) :=
  readonly_mapM _ (fun q => readonly_try ((shape_readonly p q).bind fun _ => Preserves.pure _)
    (fun _ => Preserves.pure _)) qs

theorem subscripts_readonly (q : Place) : ReadOnly (subscriptsMutable q) := by
  unfold subscriptsMutable mayChange findVar
  split
  · exact Preserves.pure _
  · exact Preserves.get.bind fun _ => Preserves.pure _

theorem passed_state (p : Program) (mode : Conv) (q : Place) : ReadOnly (passedPlace p mode q) := by
  unfold passedPlace
  exact Preserves.get.bind fun _ => (shapes_readonly p _).bind fun _ =>
    (subscripts_readonly q).bind fun _ => Preserves.pure _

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
      · rw [show intElemBool p (.var x) = pure false by rfl]
        simp only [pure_bind, Bool.and_false]
        exact (passed_state p prm.conv (.var x)).bind fun _ => Preserves.pure _

theorem generic_state (p : Program) (t : Ty) (m : Name) (xs : List Name) :
    ReadOnly (genericLocs p t m (places xs)) := by
  unfold genericLocs
  split
  · match xs with
    | [_, y] =>
      simp only [places, List.map_cons, List.map_nil, fillLoc]
      exact (passed_state p .read (.var y)).bind fun _ => Preserves.pure _
    | [] | [_] | _ :: _ :: _ :: _ => simp only [places, List.map_cons, List.map_nil]; exact Preserves.pure _
  · exact Preserves.pure _

theorem method_locs_state (p : Program) (t : Ty) (m : Name) (params : List Param) (xs : List Name) :
    ReadOnly (methodLocs p t m params (places xs)) := by
  unfold methodLocs
  exact (location_state p params xs).bind fun _ => (generic_state p t m xs).bind fun _ => Preserves.pure _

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
