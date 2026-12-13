import MojoGrimoire.Check.ElaborationDropIndex

/-!
Failure transfer for the second-pass induction of #38. Some checks catch a
failure of a probe and go on: `rejectNoneCopy` treats a failed probe as a
type that is not `None`. Where the source probe fails, the probe of the
wrapping has to fail too, which `Follows` alone does not say. A check
`act'` tracks `act` (`Tracks`) when it follows it and fails whenever `act`
fails (`Fails`). The failure need not be the same error: a wrapping may
check an operand in another order, so its first error may differ.

A check of a place on its own (reading, transferring, subscripting,
typing it) is the same check at a wrapping of the place, whose erased form
is the same, so in two states of the same shape it succeeds in one exactly
when it succeeds in the other: its failure transfers by `Follows` the other
way round (`Fails.back`).
-/

namespace MojoGrimoire.Check.TypeCleanup

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup CallInput
  StoragePreservation

/-- Whenever `act` fails from `s`, `act'` fails from `lowered`. -/
def Fails {α β : Type} (act : CheckM α) (act' : CheckM β) (s lowered : State) : Prop :=
  ∀ e, act.run s = .error e → ∃ e', act'.run lowered = .error e'

/-- `act'` from `lowered` follows `act` from `s` and fails whenever it
fails. -/
def Tracks {α β : Type} (R : α → β → Prop) (act : CheckM α) (act' : CheckM β) (s lowered : State) : Prop :=
  Follows R act act' s lowered ∧ Fails act act' s lowered

/-- A check that the other follows the other way round fails where the
other fails. -/
theorem Fails.back {α β : Type} {R : β → α → Prop} {act : CheckM α} {act' : CheckM β} {s lowered : State}
    (back : Follows R act' act lowered s) : Fails act act' s lowered := by
  intro e run
  cases h : act'.run lowered with
  | error e' => exact ⟨e',rfl⟩
  | ok pair =>
    obtain ⟨_,_,_,_,_,ran⟩ := back pair.1 pair.2 h
    rw [ran] at run; cases run

/-- A check that never fails is tracked by anything that follows it. -/
theorem Tracks.never {α β : Type} {R : α → β → Prop} {act : CheckM α} {act' : CheckM β} {s lowered : State}
    (h : Follows R act act' s lowered) (never : ∀ e, act.run s ≠ .error e) : Tracks R act act' s lowered :=
  ⟨h,fun e run => absurd run (never e)⟩

theorem Tracks.bind {α α' β β' : Type} {R : α → α' → Prop} {S : β → β' → Prop} {act : CheckM α}
    {act' : CheckM α'} {k : α → CheckM β} {k' : α' → CheckM β'} {s lowered : State} (h : Tracks R act act' s lowered)
    (next : ∀ a a' mid out, R a a' → Same mid out → Frame lowered out → act.run s = .ok (a,mid) →
      Tracks S (k a) (k' a') mid out) :
    Tracks S (act >>= k) (act' >>= k') s lowered := by
  refine ⟨h.1.bind fun a a' mid out r same frame ran => (next a a' mid out r same frame ran).1,?_⟩
  intro e run
  cases ha : act.run s with
  | error e0 =>
    obtain ⟨e',low⟩ := h.2 e0 ha
    exact ⟨e',by rw [StateT.run_bind,low]; rfl⟩
  | ok pair =>
    obtain ⟨a,mid⟩ := pair
    rw [bind_value ha] at run
    obtain ⟨a',out,r,same,frame,low⟩ := h.1 a mid ha
    obtain ⟨e',low'⟩ := (next a a' mid out r same frame ha).2 e run
    exact ⟨e',by rw [bind_value low]; exact low'⟩

theorem Tracks.pure {α β : Type} {R : α → β → Prop} {a : α} {b : β} {s lowered : State} (same : Same s lowered)
    (r : R a b) : Tracks R (Pure.pure a : CheckM α) (Pure.pure b : CheckM β) s lowered :=
  ⟨Follows.pure same r,fun _ run => (by cases run)⟩

theorem Tracks.ite {α β : Type} {R : α → β → Prop} (c : Prop) [Decidable c] {x y : CheckM α} {x' y' : CheckM β}
    {s lowered : State} (yes : c → Tracks R x x' s lowered) (no : ¬c → Tracks R y y' s lowered) :
    Tracks R (if c then x else y) (if c then x' else y') s lowered := by
  by_cases h : c
  · rw [ite_eq_left h,ite_eq_left h]; exact yes h
  · rw [ite_eq_right h,ite_eq_right h]; exact no h

theorem Tracks.discard {α β : Type} {R : α → β → Prop} {act : CheckM α} {act' : CheckM β} {s lowered : State}
    (h : Tracks R act act' s lowered) :
    Tracks Eq (do let _ ← act; Pure.pure ()) (do let _ ← act'; Pure.pure ()) s lowered :=
  h.bind fun _ _ _ _ _ same _ _ => Tracks.pure same rfl

theorem tracks_throw {α β : Type} {R : α → β → Prop} {s lowered : State} (err err' : CheckError) :
    Tracks R (throw err : CheckM α) (throw err' : CheckM β) s lowered :=
  ⟨fun _ _ run => (by cases run),fun _ _ => ⟨err',rfl⟩⟩

theorem tracks_lift {α : Type} {s lowered : State} (same : Same s lowered) (m : Except CheckError α) :
    Tracks Eq (StateT.lift m : CheckM α) (StateT.lift m) s lowered := by
  refine ⟨Follows.reads same fun a mid run => ?_,fun e run => ⟨e,?_⟩⟩
  · cases m <;> cases run
    exact ⟨rfl,rfl⟩
  · cases m <;> cases run; rfl

/-- Two read-only checks that give the same value in two states of the
same shape, either way round. -/
theorem Tracks.reads {α : Type} {act act' : CheckM α} {s lowered : State} (same : Same s lowered)
    (each : ∀ a mid, act.run s = .ok (a,mid) → mid = s ∧ act'.run lowered = .ok (a,lowered))
    (back : ∀ a mid, act'.run lowered = .ok (a,mid) → mid = lowered ∧ act.run s = .ok (a,s)) :
    Tracks Eq act act' s lowered :=
  ⟨Follows.reads same each,Fails.back (Follows.reads same.symm back)⟩

/-- The check of a lacked member has the same verdict in states that
declare the same variables, and changes neither. -/
theorem lacked_same (p : Program) {s lowered : State} (same : Same s lowered) (q : Place) (m : Name) :
    (rejectLackedMember p q m).run lowered =
      ((rejectLackedMember p q m).run s).bind fun _ => .ok ((),lowered) := by
  rw [rejectLackedMember_run,rejectLackedMember_run]
  cases q with
  | var x =>
    have found : (lowered.vars.find? (·.name == x)).isNone = (s.vars.find? (·.name == x)).isNone := by
      cases hs : s.vars.find? (·.name == x) with
      | some v =>
        obtain ⟨w,hw,_⟩ := same.fwd x v hs
        change lowered.vars.find? (·.name == x) = some w at hw
        rw [hw]; rfl
      | none =>
        cases hl : lowered.vars.find? (·.name == x) with
        | none => rfl
        | some w =>
          obtain ⟨v,hv,_⟩ := same.bwd x w hl
          change s.vars.find? (·.name == x) = some v at hv
          rw [hs] at hv; cases hv
    simp only [found]
    split <;> rfl
  | field _ _ | index _ _ | transferred _ => rfl

/-- The check of a lacked member is tracked at a place and at one that
differs from it only inside subscripts. -/
theorem tracks_lacked (p : Program) {s lowered : State} (same : Same s lowered) {q q' : Place}
    (h : stripPlace q = stripPlace q') (m : Name) :
    Tracks Eq (rejectLackedMember p q m) (rejectLackedMember p q' m) s lowered := by
  have lacked : rejectLackedMember p q' m = rejectLackedMember p q m := by
    rw [← rejectLackedMember_strip p q',← h,rejectLackedMember_strip]
  rw [lacked]
  refine ⟨fun a mid run => ?_,fun e run => ⟨e,by rw [lacked_same p same,run]; rfl⟩⟩
  have kept : mid = s := rejectLackedMember_readOnly p q m s mid a run
  rw [kept]
  exact ⟨(),lowered,rfl,same,Frame.refl _,by rw [lacked_same p same,run]; rfl⟩

theorem tracks_placeTy (p : Program) {s lowered : State} (same : Same s lowered) {q q' : Place}
    (h : stripPlace q = stripPlace q') : Tracks Eq (placeTy p q) (placeTy p q') s lowered :=
  ⟨follows_placeTy p same h,Fails.back (follows_placeTy p same.symm h.symm)⟩

theorem tracks_use (p : Program) (asRef : Bool) {s lowered : State} (same : Same s lowered) (quiet : Silent lowered)
    {q q' : Place} (h : stripPlace q = stripPlace q') :
    Tracks Eq (usePlace p asRef q) (usePlace p asRef q') s lowered :=
  ⟨follows_use p asRef same quiet h,Fails.back (follows_use p asRef same.symm (same.symm.frame.silent quiet) h.symm)⟩

theorem tracks_noOwn {s lowered : State} (same : Same s lowered) {q q' : Place} (h : stripPlace q = stripPlace q') :
    Tracks Eq (noOwnOrigin q) (noOwnOrigin q') s lowered :=
  ⟨follows_noOwn same h,Fails.back (follows_noOwn same.symm h.symm)⟩

theorem tracks_transfer (p : Program) {s lowered : State} (same : Same s lowered) (quiet : Silent lowered)
    {q q' : Place} (h : stripPlace q = stripPlace q') :
    Tracks Eq (transferPlace p q) (transferPlace p q') s lowered :=
  ⟨follows_transfer p same quiet h,Fails.back (follows_transfer p same.symm (same.symm.frame.silent quiet) h.symm)⟩

theorem tracks_subscript (p : Program) {s lowered : State} (same : Same s lowered) (quiet : Silent lowered)
    {q q' : Place} (h : stripPlace q = stripPlace q') (k : Nat) :
    Tracks Eq (subscript p q k) (subscript p q' k) s lowered :=
  ⟨follows_subscript p same quiet h k,
    Fails.back (follows_subscript p same.symm (same.symm.frame.silent quiet) h.symm k)⟩

theorem catch_ok {α : Type} {x : CheckM α} {h : CheckError → CheckM α} {s : State} {v : α × State}
    (ok : x.run s = .ok v) : (tryCatch x h).run s = .ok v := by
  show tryCatch (x.run s) (fun e => (h e).run s) = _
  rw [ok]; rfl

/-- A check that turns its failure into a constant `d` tracks the same
check that does: on a failure both handlers run from the states the check started in,
and the check's success transfers with its value. -/
theorem tracks_tryCatch_const {α : Type} {x x' : CheckM α} {d : α} {s lowered : State}
    (same : Same s lowered) (h : Tracks Eq x x' s lowered) :
    Tracks Eq (tryCatch x (fun _ => pure d)) (tryCatch x' (fun _ => pure d)) s lowered := by
  refine ⟨?_,?_⟩
  · intro a mid run
    cases hx : x.run s with
    | error e =>
      have runS : (tryCatch x (fun _ => pure d)).run s = .ok (d,s) := by
        rw [try_fails _ _ _ _ hx]; rfl
      rw [runS] at run; cases run
      obtain ⟨e', hx'⟩ := h.2 e hx
      have runL : (tryCatch x' (fun _ => pure d)).run lowered = .ok (d,lowered) := by
        rw [try_fails _ _ _ _ hx']; rfl
      exact ⟨d, lowered, rfl, same, Frame.refl _, runL⟩
    | ok pair =>
      obtain ⟨v,mid⟩ := pair
      obtain ⟨v',out,rv,same1,frame,run'⟩ := h.1 v mid hx
      have runS : (tryCatch x (fun _ => pure d)).run s = .ok (v,mid) := catch_ok hx
      rw [runS] at run; cases run
      exact ⟨v', out, rv, same1, frame, catch_ok run'⟩
  · intro e run
    cases hx : x.run s with
    | error _ =>
      have runS : (tryCatch x (fun _ => pure d)).run s = .ok (d,s) := by
        rw [try_fails _ _ _ _ hx]; rfl
      rw [runS] at run; cases run
    | ok pair =>
      obtain ⟨v,mid⟩ := pair
      have runS : (tryCatch x (fun _ => pure d)).run s = .ok (v,mid) := catch_ok hx
      rw [runS] at run; cases run

end MojoGrimoire.Check.TypeCleanup
