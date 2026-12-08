import MojoGrimoire.Check.ElaborationDropArgs

/-!
Passing a place argument, at a place and a wrapping of it, in two quiet
states of the same shape: reading it, copying it, and requiring that it
may change give the same results, a failure included, since each reads
only the erased place and the bindings (`tracks_passPlace`). A place
through the element of an `Int` passed `mut` or `ref` is passed as the
temporary the compiler passes (`passIntElem`), which reads the place and
requires it to be mutable for a `mut` temporary.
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

/-- A check that turns its failure into `none` tracks the same check that
does: on a failure both handlers run from the states the check started in,
and the check's success transfers with its value. -/
theorem tracks_tryCatch_none {α : Type} {x x' : CheckM (Option α)} {s lowered : State}
    (same : Same s lowered) (h : Tracks Eq x x' s lowered) :
    Tracks Eq (tryCatch x (fun _ => pure none)) (tryCatch x' (fun _ => pure none)) s lowered := by
  refine ⟨?_,?_⟩
  · intro a mid run
    cases hx : x.run s with
    | error e =>
      have runS : (tryCatch x (fun _ => pure none)).run s = .ok (none,s) := by
        rw [try_fails _ _ _ _ hx]; rfl
      rw [runS] at run; cases run
      obtain ⟨e', hx'⟩ := h.2 e hx
      have runL : (tryCatch x' (fun _ => pure none)).run lowered = .ok (none,lowered) := by
        rw [try_fails _ _ _ _ hx']; rfl
      exact ⟨none, lowered, rfl, same, Frame.refl _, runL⟩
    | ok pair =>
      obtain ⟨v,mid⟩ := pair
      obtain ⟨v',out,rv,same1,frame,run'⟩ := h.1 v mid hx
      have runS : (tryCatch x (fun _ => pure none)).run s = .ok (v,mid) := catch_ok hx
      rw [runS] at run; cases run
      exact ⟨v', out, rv, same1, frame, catch_ok run'⟩
  · intro e run
    cases hx : x.run s with
    | error _ =>
      have runS : (tryCatch x (fun _ => pure none)).run s = .ok (none,s) := by
        rw [try_fails _ _ _ _ hx]; rfl
      rw [runS] at run; cases run
    | ok pair =>
      obtain ⟨v,mid⟩ := pair
      have runS : (tryCatch x (fun _ => pure none)).run s = .ok (v,mid) := catch_ok hx
      rw [runS] at run; cases run

/-- Whether a place is the element of an `Int` depends on the declared types
of its bindings and the erased place only, so it tracks at a wrapping of the
place. -/
theorem tracks_intElemBool (p : Program) (q q' : Place) (w : WrapsPlace q q') {s lowered : State}
    (same : Same s lowered) : Tracks Eq (intElemBool p q) (intElemBool p q') s lowered := by
  cases w with
  | var x => exact Tracks.pure same rfl
  | field f w => exact Tracks.pure same rfl
  | transferred w => exact Tracks.pure same rfl
  | index w i held =>
    rename_i a b ia ib
    simp only [intElemBool, intElem]
    refine (tracks_tryCatch_none same ?_).bind fun v v' mid out eq same1 frame _ => ?_
    · refine (tracks_placeTy p same w.strip).bind fun t t' mid out eq same1 frame _ => ?_
      subst eq
      exact Tracks.pure same1 rfl
    · subst eq
      exact Tracks.pure same1 rfl

/-- Passing a place through the element of an `Int` to a `mut` or `ref`
parameter tracks at a wrapping of it: the value is read, and a `mut`
temporary must be mutable. -/
theorem tracks_passIntElem (p : Program) (fit : Fit) (prm : Param) {q q' : Place} (w : WrapsPlace q q')
    {s lowered : State} (same : Same s lowered) (quiet : Silent lowered) :
    Tracks (fun a b => located a = located b) (passIntElem p fit prm q) (passIntElem p fit prm q')
      s lowered := by
  unfold passIntElem
  refine (readPlace_tracks p same quiet w.strip).bind fun u u' mid out eq same1 frame _ => ?_
  subst eq
  refine (tracks_expectArg same1 fit prm.ty u).bind fun _ _ mid1 out1 _ same2 frame1 _ => ?_
  apply Tracks.ite
  · intro _
    refine (tracks_requireMutable same2 w.strip fit).bind fun _ _ mid2 out2 _ same3 frame2 _ => ?_
    refine (tracks_mark same3).bind fun k k' _ _ eq same4 _ _ => ?_
    subst eq
    exact Tracks.pure same4 (by simp [located,w.strip])
  · intro _
    refine (tracks_mark same2).bind fun k k' _ _ eq same3 _ _ => ?_
    subst eq
    exact Tracks.pure same3 (by simp [located])

/-- A place argument, passed as a place, tracks a wrapping of it. -/
theorem placeArg_tracks (p : Program) (fit : Fit) (callee : Name) (prm : Param) (load : ArgLoad) (q q' : Place)
    (w : WrapsPlace q q') {s lowered : State} (st : Start p s lowered (releasesPlace q'))
    (h : DropBelow p (5 * sizeOf q + 4)) :
    Tracks (fun a b => located a = located b) (checkArg p fit callee prm load (.place q))
      (checkArg p fit callee prm load (.place q')) s lowered := by
  rw [checkArg_place, checkArg_place]
  refine (h.checkIndices q q' s lowered (by omega) w st).bind fun _ _ mid out _ same frame _ => ?_
  split
  · refine (tracks_intElemBool p q q' w same).bind fun b b' mid1 out1 eqb same1 frame1 _ => ?_
    subst eqb
    apply Tracks.ite
    · intro _
      exact tracks_passIntElem p fit prm w same1 ((frame.trans frame1).silent st.quiet)
    · intro _
      refine (tracks_passPlace p same1 ((frame.trans frame1).silent st.quiet) w.strip fit callee prm.conv prm.ty).bind
        fun _ _ mid2 out2 _ same2 frame2 _ => ?_
      refine (tracks_mark same2).bind fun k k' _ _ eq same3 _ _ => ?_
      subst eq
      exact Tracks.pure same3 (by simp [located,w.strip])
  · refine (tracks_passPlace p same (frame.silent st.quiet) w.strip fit callee prm.conv prm.ty).bind
      fun _ _ mid2 out2 _ same2 frame2 _ => ?_
    refine (tracks_mark same2).bind fun k k' _ _ eq same3 _ _ => ?_
    subst eq
    exact Tracks.pure same3 (by simp [located,w.strip])

end MojoGrimoire.Check.TypeCleanup
