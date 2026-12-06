import MojoGrimoire.Check.ElaborationDropArgs

/-!
Passing a place argument, at a place and a wrapping of it, in two quiet
states of the same shape: reading it, copying it, and requiring that it
may change give the same results, a failure included, since each reads
only the erased place and the bindings (`tracks_passPlace`). A place
through the element of an `Int` passed `mut` or `ref` is rejected after
its indices are checked again with every check on (`rejectIntElemArg`),
outside a quiet start; that rerun is a premise here (`IntElemRerun`).
-/

namespace MojoGrimoire.Check.TypeCleanup

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup CallInput
  StoragePreservation

theorem tracks_implicitCopy (p : Program) {s lowered : State} (same : Same s lowered) (t : Ty) :
    Tracks Eq (requireImplicitCopy p t) (requireImplicitCopy p t) s lowered := by
  have copies : lowered.copyChecks = s.copyChecks := by rw [same.2]
  unfold requireImplicitCopy
  have getS : (get : CheckM State).run s = .ok (s,s) := rfl
  have getL : (get : CheckM State).run lowered = .ok (lowered,lowered) := rfl
  refine ⟨fun a mid run => ?_,fun err run => ?_⟩
  · rw [bind_value getS] at run
    rw [bind_value getL,copies]
    split at run
    · cases run
    · rename_i off
      rw [ite_eq_right off]; cases run
      exact ⟨(),lowered,rfl,same,Frame.refl _,rfl⟩
  · rw [bind_value getS] at run
    rw [bind_value getL,copies]
    split at run
    · rename_i on
      rw [ite_eq_left on]; exact ⟨_,rfl⟩
    · cases run

theorem tracks_requireMutable {s lowered : State} (same : Same s lowered) {q q' : Place}
    (h : stripPlace q = stripPlace q') (fit : Fit) :
    Tracks Eq (requireMutable q fit) (requireMutable q' fit) s lowered := by
  unfold requireMutable
  rw [← split_wraps h]
  refine (tracks_lookup same _).bind fun v v' mid out key same1 _ _ => ?_
  have access : v'.access = v.access := by
    simp only [bindingKey,Prod.mk.injEq] at key; exact key.2.2.symm
  rw [access,← through_strip q',← h,through_strip]
  exact Tracks.ite _ (fun _ => Tracks.pure same1 rfl) (fun _ => tracks_throw _ _)

/-- Passing a place, at a place and a wrapping of it. -/
theorem tracks_passPlace (p : Program) {s lowered : State} (same : Same s lowered) (quiet : Silent lowered)
    {q q' : Place} (h : stripPlace q = stripPlace q') (fit : Fit) (callee : Name) (c : Conv) (t : Ty) :
    Tracks Eq (passPlace p fit callee c t q) (passPlace p fit callee c t q') s lowered := by
  have read := readPlace_tracks p same quiet h
  cases c with
  | read | ref =>
    simp only [passPlace]
    exact read.bind fun u u' _ _ eq same1 _ _ => by subst eq; exact tracks_expectArg same1 fit t u
  | mutable =>
    simp only [passPlace]
    refine read.bind fun u u' _ _ eq same1 _ _ => ?_
    subst eq
    exact (tracks_expectArg same1 fit t u).bind fun _ _ _ _ _ same2 _ _ => tracks_requireMutable same2 h fit
  | owned =>
    simp only [passPlace,copyPlace]
    have copy : Tracks (Eq : Ty → Ty → Prop) (do let u ← readPlace p q; requireImplicitCopy p u; Pure.pure u)
        (do let u ← readPlace p q'; requireImplicitCopy p u; Pure.pure u) s lowered :=
      read.bind fun u u' _ _ eq same1 _ _ => by
        subst eq
        exact (tracks_implicitCopy p same1 u).bind fun _ _ _ _ _ same2 _ _ => Tracks.pure same2 rfl
    exact copy.bind fun u u' _ _ eq same1 _ _ => by subst eq; exact tracks_expectArg same1 fit t u
  | out | deinit => simp only [passPlace]; exact tracks_throw _ _

/-- The rerun of the indices of a place through the element of an `Int`,
with every check on, at the place and at a wrapping of it: discharged by
the part of the induction that covers checks with every check on (#38). -/
def IntElemRerun (p : Program) (q q' : Place) (s lowered : State) : Prop :=
  Tracks Eq (rejectIntElem p q (checkIndices p q)) (rejectIntElem p q' (checkIndices p q')) s lowered

theorem tracks_rejectIntElemArg (p : Program) {s lowered : State} (same : Same s lowered) (c : Conv) {q q' : Place}
    (rerun : (c == .mutable || c == .ref) = true → IntElemRerun p q q' s lowered) :
    Tracks Eq (rejectIntElemArg p c q (checkIndices p q)) (rejectIntElemArg p c q' (checkIndices p q')) s lowered := by
  unfold rejectIntElemArg
  exact Tracks.ite _ (fun on => rerun on) (fun _ => Tracks.pure same rfl)

/-- A place argument, passed as a place, tracks a wrapping of it once its
rerun does. -/
theorem placeArg_tracks (p : Program) (fit : Fit) (callee : Name) (prm : Param) (load : ArgLoad) (q q' : Place)
    (w : WrapsPlace q q') {s lowered : State} (st : Start p s lowered (releasesPlace q'))
    (h : DropBelow p (5 * sizeOf q + 4)) (rerun : (prm.conv == .mutable || prm.conv == .ref) = true →
      IntElemRerun p q q' s lowered) :
    Tracks (fun a b => located a = located b) (checkArg p fit callee prm load (.place q))
      (checkArg p fit callee prm load (.place q')) s lowered := by
  simp only [checkArg]
  refine (tracks_rejectIntElemArg p st.same prm.conv rerun).bind fun _ _ mid out _ same frame _ => ?_
  refine (h.checkIndices q q' mid out (by omega) w (st.next same frame fun _ m => m)).bind
    fun _ _ mid1 out1 _ same1 frame1 _ => ?_
  refine (tracks_passPlace p same1 ((frame.trans frame1).silent st.quiet) w.strip fit callee prm.conv prm.ty).bind
    fun _ _ mid2 out2 _ same2 _ _ => ?_
  refine (tracks_mark same2).bind fun k k' _ _ eq same3 _ _ => ?_
  subst eq
  exact Tracks.pure same3 (by simp [located,w.strip])

end MojoGrimoire.Check.TypeCleanup
