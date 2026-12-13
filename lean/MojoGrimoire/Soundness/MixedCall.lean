import MojoGrimoire.Soundness.MixedArgs

/-!
Ordinary calls in expressions and statements of a borrowing body.
Argument expressions run with the caller's permissions. The callee
has only its own mutable arguments, and on return the caller releases
the read-only struct temporaries.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

variable {prog : Program} {vars : List VarState} {env : Env} {fd : FunDecl} {args : List Expr}
  {m : Machine} {building : Bool} {fuel : Nat} {allowed : List Ref} {accepted : checkProgram prog = .ok ()}

/-- An ordinary call can receive delayed scalar operands, nested
calls, borrows and constructions in any order. The effects before
entry and after return are both within the caller's permissions. -/
theorem evalCall_mixed {f : Name} {n : Nat} (discard : Bool)
    (callee : ScalarCalleeAt MixedParam prog f fd)
    (run : ArgsRunAt prog (.borrowed accepted allowed fuel) vars env fd args .mixed .mixed)
    (budget : n + 1 ≤ fuel)
    (frame : ScalarFrameAt true prog m.store vars env building)
    (permit : FieldPermissions vars env allowed)
    (body : FieldBlock prog fd fuel) :
    Executes (evalCall prog (n + 1) env (.call f args) [] [] [] discard) m (fun r store =>
      (discard = true → r = .value .none) ∧ (discard = false → Returns fd.result r) ∧
        OverwritesAt allowed env m.store store) := by
  have noOut := fun p mem => (callee.params p mem).noOut
  have covered := permit.covers frame run.checked.writable
  let effect := OverwritesAt allowed env m.store
  refine RunsAs.executes (callOrder (Q := fun r s => Returns fd.result r ∧ effect s.store)
    (findStruct_free callee.free) callee.found noOut callee.origin
    (evalArgs_mixed callee.params run (Nat.le_of_succ_le budget) frame).runs
    (fun _ _ h => h.2.1) ?_ ?_)
  · rintro ps after ⟨len, loads, typed, origins, copy, grown, distinct, high, noBack⟩
    obtain ⟨s, _, _, rfl, located, exclusive⟩ := run.checked.exclusive
    have apart := PlacesApart.ofChecked located exclusive frame.apart run.arity origins
    have bind := bindFields (m := after) (n - 1) noOut run.arity apart
      len typed origins copy distinct
      (fun l hl b hb => Nat.ne_of_lt (Nat.lt_of_lt_of_le (frame.allocated b hb) (high l hl))) noBack
    apply Executes.runs (post := fun r store => Returns fd.result r ∧ effect store)
    refine body.call n (by omega) callee.origin (fun p mem => (callee.params p mem).body)
      (accepted_params_distinct accepted callee.mem) frame.noDeinit bind ?_
    intro r state returned _ effectBody
    have writes := grown.trans ((effectBody.within covered).mono (fun _ mem => (List.mem_filter.mp mem).1))
    have each : ∀ p ∈ ps, NoPendingTemp p := fun p mem => (loads p mem).noPendingTemp
    refine (callEnd_temps frame.noDeinit each (fun i q atArg => ?_) distinct noBack
      (fun _ => destroy_returned returned prog n state)).weaken fun _ _ ⟨size, kept⟩ =>
        writes.past size _ high kept
    have inArgs : Arg.temp q ∈ ps.map (pendingValue after.store) :=
      List.mem_map.mpr ⟨_, List.mem_of_getElem? atArg, rfl⟩
    obtain ⟨p, pair⟩ := exists_zip_of_mem len inArgs
    obtain ⟨-, path, -, w, slot, whole⟩ := (typed _ _ pair).overwrite effectBody (.inr accepted)
    exact ⟨path, w, p.ty, slot, whole⟩
  · rintro r state ⟨⟨v, rfl, hv⟩, grown⟩
    cases discard
    · exact ⟨nofun, fun _ => ⟨v, rfl, hv⟩, grown⟩
    · exact ⟨fun _ => rfl, nofun, grown⟩

/-- The body induction at smaller fuel supplies the ordinary step of
the expression induction. Explicit initializer steps are separate. -/
theorem evalTypedMixed {e t}
    (typed : ScalarTypedIn .mixed prog True vars e t)
    (permit : FieldPermissions vars env allowed)
    (bodies : ∀ fd ∈ prog.funs, FieldBlock prog fd fuel)
    (initializers : ∀ {S sd fd args}, CallSite S args e → findStruct prog S = some sd → constructs prog S = true →
      sd.init = some fd → initializerEligible prog sd fd = true →
      ArgsRunAt prog (.borrowed accepted allowed fuel) vars env {fd with params := fd.params.tail} args .mixed .roots →
      CallRunsAt prog (.borrowed accepted allowed fuel) vars env S args
        (fun r => ∃ v, r = .value v ∧ WholeValue prog (.struct S) v)) :
    TypedRunsAt prog (.borrowed accepted allowed fuel) vars env e t :=
  evalTypedAt typed {
    ordinary := fun {_ _ _} _ callee run {_} _ _ budget frame =>
      (evalCall_mixed false callee run budget frame permit (bodies _ callee.mem)).weaken
        fun _ _ ⟨_, value, effect⟩ => ⟨value rfl, effect⟩
    initializer := initializers
  }

end MojoGrimoire.Soundness
