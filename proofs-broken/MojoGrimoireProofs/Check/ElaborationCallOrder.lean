import MojoGrimoireProofs.Check.ElaborationCallArguments

/-!
Successful call validation keeps the original parameter matching action.
The alternate type and copy diagnostics only affect rejected calls.
Location collection, receiver selection and name probes leave the state intact.
-/

namespace MojoGrimoire.Check.CallInput

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup CallBorrow CallLive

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

end MojoGrimoire.Check.CallInput
