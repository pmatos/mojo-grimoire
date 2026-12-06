import MojoGrimoire.Check.ElaborationDropArgStep

/-!
The first checks of a call in the step of `TypeCleanup.DropBelow` for a
call: the probe that types a call's arguments before it reads its first
one (`typeFirst`), the check that the receiver of an in-place method may
change (`requireInPlace`), and the rejection of a call of a variable
(`rejectCalledVar`). Each tracks its source check at a wrapping of the
arguments.

`typeFirst` restores the state it starts from, so it tracks its source
check when it succeeds and fails alike. For an in-place method it types
the receiver in the type phase (`tracks_inTypePhase`). For a subscript of
a struct that inference makes a call of `__getitem__`, it types the other
arguments in the type phase (`firstLoop`) and tolerates a failure with
`noMatchingInit` of `Int` (`intInit`). Tracking says that the two typings
fail together, not with which error, so that tolerance needs a premise:
the two failures agree on whether they are that error (`FirstClass`). In
a type-phase state with no every-check setting, that error comes only from
the rerun of `rejectIntElem` with every check on, so the premise belongs
with that rerun's (`IntElemRerun`), which must also give this agreement.
-/

namespace MojoGrimoire.Check.TypeCleanup

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup CallInput
  StoragePreservation

/-- A check run in the type phase tracks its source check when the two
track each other from the type-phase forms of their states. -/
theorem tracks_inTypePhase {α β : Type} {R : α → β → Prop} {x : CheckM α} {x' : CheckM β} {s lowered : State}
    (same : Same s lowered) (h : Tracks R x x' (typePhaseOf s) (typePhaseOf lowered)) :
    Tracks R (inTypePhase x) (inTypePhase x') s lowered := by
  have phase : lowered.phase = s.phase := by rw [same.2]
  have every : lowered.allChecks = s.allChecks := by rw [same.2]
  refine ⟨fun a mid run => ?_,fun e run => ?_⟩
  · rw [inTypePhase_run] at run
    cases hx : x.run (typePhaseOf s) with
    | error e => rw [hx] at run; cases run
    | ok pair =>
      rw [hx] at run
      cases run
      obtain ⟨b,out,r,sm,frame,low⟩ := h.1 pair.1 pair.2 hx
      refine ⟨b,{out with phase := lowered.phase,allChecks := lowered.allChecks},r,⟨sm.1,?_⟩,
        ⟨frame.1,frame.2.1,rfl,rfl⟩,by rw [inTypePhase_run,low]; rfl⟩
      rw [phase,every,sm.2]
  · rw [inTypePhase_run] at run
    cases hx : x.run (typePhaseOf s) with
    | error e0 =>
      obtain ⟨e',low⟩ := h.2 e0 hx
      exact ⟨e',by rw [inTypePhase_run,low]; rfl⟩
    | ok pair => rw [hx] at run; cases run

/-- The typing of the arguments after the first of a call of `__getitem__`
that inference made, as `typeFirst` runs it. -/
def firstLoop (prog : Program) (ps : List Param) (rest : List (Expr × CheckM Ty)) : CheckM Unit := do
  for (prm, a, t) in ps.zip rest do
    let ty ← t
    unless ty == .unknown do
      expect prm.ty ty
      if prm.conv == .owned && a matches .place _ && copyingOf prog ty != .implicit then
        throw (CheckError.implicitCopy ty)

/-- The error that `typeFirst` tolerates. -/
def intInit : CheckError → Bool
  | .noMatchingInit .int => true
  | _ => false

/-- The pairs of an argument and its typing that `typeFirst` takes. -/
def typings (prog : Program) (rest : List Expr) : List (Expr × CheckM Ty) := rest.map fun a => (a, typeArg prog a)

/-- The premise of the step for `typeFirst`: when the typing of the other
arguments of a call of `__getitem__` fails at the source and at the
wrapping, both failures are the tolerated error or neither is. -/
def FirstClass (prog : Program) (ps : List Param) (rest rest' : List Expr) (s lowered : State) : Prop :=
  ∀ e e', (inTypePhase (firstLoop prog ps (typings prog rest))).run s = .error e →
    (inTypePhase (firstLoop prog ps (typings prog rest'))).run lowered = .error e' → intInit e = intInit e'

theorem typings_attach (prog : Program) (rest : List Expr) :
    (rest.attach.map fun ⟨a, _⟩ => (a, typeArg prog a)) = typings prog rest := by
  simp only [typings]
  exact List.attach_map_val (f := fun a => (a, typeArg prog a))

theorem typeFirst_inPlace (prog : Program) (f : Name) (recv : CheckM Unit) (rest : List (Expr × CheckM Ty))
    (s : State) (ip : inPlaceCallee f = true) :
    (typeFirst prog f recv rest).run s = ((inTypePhase recv).run s).bind fun _ => .ok ((),s) := by
  have getS : (get : CheckM State).run s = .ok (s,s) := rfl
  unfold typeFirst
  rw [bind_value getS]
  simp only [ip,ite_true]
  rw [StateT.run_bind]
  cases (inTypePhase recv).run s <;> rfl

/-- The handler with which `typeFirst` tolerates `noMatchingInit` of `Int`. -/
def tolerate (err : CheckError) : CheckM Unit := unless err matches .noMatchingInit .int do throw err

theorem tolerate_run (e : CheckError) (s : State) :
    (tolerate e).run s = if intInit e then .ok ((),s) else .error e := by
  unfold tolerate
  cases e <;> (try rename_i t; cases t) <;> rfl

theorem typeFirst_getitem (prog : Program) (f : Name) (recv : CheckM Unit) (rest : List (Expr × CheckM Ty))
    (s : State) (ip : inPlaceCallee f = false) (x : Name) (sig : Signature)
    (callee : calleeMethod f = some (x, "__getitem__", false)) (hs : callSig prog f = .ok sig) :
    (typeFirst prog f recv rest).run s = ((tryCatch (inTypePhase (firstLoop prog (sig.params.drop 1) rest))
      tolerate).run s).bind fun _ => .ok ((),s) := by
  have getS : (get : CheckM State).run s = .ok (s,s) := rfl
  unfold typeFirst
  rw [bind_value getS]
  simp only [ip,Bool.false_eq_true,ite_false,callee,hs]
  show ((tryCatch (inTypePhase (firstLoop prog (sig.params.drop 1) rest)) tolerate : CheckM Unit) >>=
    fun _ => set s).run s = _
  rw [StateT.run_bind]
  cases (tryCatch _ _ : CheckM Unit).run s <;> rfl

theorem typeFirst_other (prog : Program) (f : Name) (recv : CheckM Unit) (rest : List (Expr × CheckM Ty))
    (s : State) (ip : inPlaceCallee f = false)
    (other : ∀ x sig, calleeMethod f = some (x, "__getitem__", false) → callSig prog f ≠ .ok sig) :
    (typeFirst prog f recv rest).run s = .ok ((),s) := by
  have getS : (get : CheckM State).run s = .ok (s,s) := rfl
  unfold typeFirst
  rw [bind_value getS]
  simp only [ip,Bool.false_eq_true,ite_false]
  split
  · rename_i x sig heq
    simp only [Prod.mk.injEq] at heq
    exact absurd heq.2 (other x sig heq.1)
  · rfl

/-- The one step of `firstLoop`: an argument and its parameter. -/
def firstStep (prog : Program) (prm : Param) (a : Expr) : CheckM Unit := do
  let ty ← typeArg prog a
  unless ty == .unknown do
    expect prm.ty ty
    if prm.conv == .owned && a matches .place _ && copyingOf prog ty != .implicit then
      throw (CheckError.implicitCopy ty)

theorem firstLoop_cons (prog : Program) (prm : Param) (ps : List Param) (a : Expr) (rest : List Expr) :
    firstLoop prog (prm :: ps) (typings prog (a :: rest)) =
      (do firstStep prog prm a; firstLoop prog ps (typings prog rest)) := by
  simp only [firstLoop,firstStep,typings,List.map_cons,List.zip_cons_cons,List.forIn_cons,bind_assoc]
  congr 1
  funext ty
  split
  · simp only [pure_bind]
  · simp only [bind_assoc]
    congr 1
    funext u
    split <;> split
    all_goals first | rfl | simp only [pure_bind]

theorem firstLoop_none (prog : Program) (rest : List Expr) : firstLoop prog [] (typings prog rest) = pure () := by
  cases rest <;> rfl

/-- An action that restores its start state once `act` succeeds tracks the
same action at a wrapping when `act` does. -/
theorem tracks_restore {α β : Type} {R : α → β → Prop} {act : CheckM α} {act' : CheckM β} {x x' : CheckM Unit}
    {s lowered : State} (same : Same s lowered) (h : Tracks R act act' s lowered)
    (hx : x.run s = (act.run s).bind fun _ => .ok ((),s))
    (hx' : x'.run lowered = (act'.run lowered).bind fun _ => .ok ((),lowered)) : Tracks Eq x x' s lowered := by
  refine ⟨fun a mid run => ?_,fun e run => ?_⟩
  · rw [hx] at run
    cases ha : act.run s with
    | error e => rw [ha] at run; cases run
    | ok v =>
      obtain ⟨b,out,_,_,_,low⟩ := h.1 v.1 v.2 ha
      rw [ha] at run; cases run
      exact ⟨(),lowered,rfl,same,Frame.refl _,by rw [hx',low]; rfl⟩
  · rw [hx] at run
    cases ha : act.run s with
    | ok v => rw [ha] at run; cases run
    | error e0 =>
      obtain ⟨e',low⟩ := h.2 e0 ha
      exact ⟨e',by rw [hx',low]; rfl⟩

/-- The typing of `typeFirst` with its tolerated error caught tracks its
source when the typings track and their failures agree on that error. -/
theorem tracks_tolerate {L L' : CheckM Unit} {s lowered : State} (same : Same s lowered) (h : Tracks Eq L L' s lowered)
    (cls : ∀ e e', L.run s = .error e → L'.run lowered = .error e' → intInit e = intInit e') :
    Tracks Eq (tryCatch L tolerate) (tryCatch L' tolerate) s lowered := by
  refine ⟨fun a mid run => ?_,fun e run => ?_⟩
  · cases hl : L.run s with
    | ok v =>
      obtain ⟨b,out,eq,sm,frame,low⟩ := h.1 v.1 v.2 hl
      rw [catch_ok hl] at run; cases run
      exact ⟨b,out,eq,sm,frame,catch_ok low⟩
    | error e =>
      obtain ⟨e',low⟩ := h.2 e hl
      rw [try_fails _ _ _ _ hl,tolerate_run] at run
      split at run
      · rename_i on
        cases run
        have on' : intInit e' = true := (cls e e' hl low) ▸ on
        exact ⟨(),lowered,rfl,same,Frame.refl _,by rw [try_fails _ _ _ _ low,tolerate_run,ite_eq_left on']⟩
      · cases run
  · cases hl : L.run s with
    | ok v => rw [catch_ok hl] at run; cases run
    | error e0 =>
      obtain ⟨e',low⟩ := h.2 e0 hl
      rw [try_fails _ _ _ _ hl,tolerate_run] at run
      split at run
      · cases run
      · rename_i off
        have off' : ¬intInit e' = true := (cls e0 e' hl low) ▸ off
        exact ⟨e',by rw [try_fails _ _ _ _ low,tolerate_run,ite_eq_right off']⟩

/-- `typeFirst` tracks its source check when its typing of the receiver of
an in-place method does, and, for a call of `__getitem__`, its typing of
the other arguments does, with failures that agree on the tolerated
error. -/
theorem typeFirst_step (prog : Program) (f : Name) {recv recv' : CheckM Unit} {rest rest' : List Expr}
    {s lowered : State} (same : Same s lowered)
    (hrecv : inPlaceCallee f = true → Tracks Eq (inTypePhase recv) (inTypePhase recv') s lowered)
    (hloop : ∀ sig, callSig prog f = .ok sig →
      Tracks Eq (inTypePhase (firstLoop prog (sig.params.drop 1) (typings prog rest)))
        (inTypePhase (firstLoop prog (sig.params.drop 1) (typings prog rest'))) s lowered)
    (cls : ∀ sig, callSig prog f = .ok sig → FirstClass prog (sig.params.drop 1) rest rest' s lowered) :
    Tracks Eq (typeFirst prog f recv (typings prog rest)) (typeFirst prog f recv' (typings prog rest')) s lowered := by
  cases ip : inPlaceCallee f
  · by_cases hit : ∃ x sig, calleeMethod f = some (x,"__getitem__",false) ∧ callSig prog f = .ok sig
    · obtain ⟨x,sig,callee,hs⟩ := hit
      exact tracks_restore same (tracks_tolerate same (hloop sig hs) (cls sig hs))
        (typeFirst_getitem prog f recv _ s ip x sig callee hs)
        (typeFirst_getitem prog f recv' _ lowered ip x sig callee hs)
    · have other : ∀ x sig, calleeMethod f = some (x,"__getitem__",false) → callSig prog f ≠ .ok sig :=
        fun x sig c hs => hit ⟨x,sig,c,hs⟩
      exact tracks_restore same (Tracks.pure (R := fun (_ _ : Unit) => True) (a := ()) (b := ()) same trivial)
        (by rw [typeFirst_other prog f recv _ s ip other]; rfl)
        (by rw [typeFirst_other prog f recv' _ lowered ip other]; rfl)
  · exact tracks_restore same (hrecv ip) (typeFirst_inPlace prog f recv _ s ip)
      (typeFirst_inPlace prog f recv' _ lowered ip)

theorem Tracks.ite2 {α β : Type} {R : α → β → Prop} {c c' : Prop} [Decidable c] [Decidable c'] {x y : CheckM α}
    {x' y' : CheckM β} {s lowered : State} (iff : c' ↔ c) (yes : c → Tracks R x x' s lowered)
    (no : ¬c → Tracks R y y' s lowered) : Tracks R (if c then x else y) (if c' then x' else y') s lowered := by
  by_cases h : c
  · rw [ite_eq_left h,ite_eq_left (iff.mpr h)]; exact yes h
  · rw [ite_eq_right h,ite_eq_right (fun h' => h (iff.mp h'))]; exact no h

theorem tracks_firstStep (prog : Program) (prm : Param) {a a' : Expr} (w : Wraps a a') {s lowered : State}
    (ty : Tracks Eq (typeArg prog a) (typeArg prog a') s lowered) :
    Tracks Eq (firstStep prog prm a) (firstStep prog prm a') s lowered := by
  unfold firstStep
  refine ty.bind fun t t' mid out eq same _ _ => ?_
  subst eq
  apply Tracks.ite _ (fun _ => Tracks.pure same rfl)
  intro _
  refine (tracks_expect same _ _).bind fun _ _ m o _ sm _ _ => ?_
  refine Tracks.ite2 ?_ (fun _ => tracks_throw _ _) (fun _ => Tracks.pure sm rfl)
  cases w <;> (try unfold withDropsOf) <;> first
    | (simp; done)
    | (split <;> rename_i heq <;> (try (split at heq <;> cases heq)) <;> simp_all)

theorem tracks_firstLoop (prog : Program) {n : Nat} (h : DropBelow prog n) :
    (ps : List Param) → {rest rest' : List Expr} → WrapsList rest rest' → 5 * sizeOf rest < n →
    {s lowered : State} → Start prog s lowered (releasesList rest') →
    Tracks Eq (firstLoop prog ps (typings prog rest)) (firstLoop prog ps (typings prog rest')) s lowered
  | [], _, _, _, _, _, _, st => by rw [firstLoop_none,firstLoop_none]; exact Tracks.pure st.same rfl
  | _ :: _, _, _, .nil, _, _, _, st => by exact Tracks.pure st.same rfl
  | prm :: ps, _, _, .cons (e := a) (e' := a') (es := rest) (es' := rest') w ws, lt, s, lowered, st => by
    rw [firstLoop_cons,firstLoop_cons]
    refine (tracks_firstStep prog prm w (h.typeArg a a' s lowered (by drop_bound) w
      (st.sub fun _ m => by simp [releasesList,m]))).bind fun _ _ mid out _ same frame _ => ?_
    exact tracks_firstLoop prog h ps ws (by drop_bound) (st.next same frame fun _ m => by simp [releasesList,m])

theorem Wraps.notPlace {a a' : Expr} (w : Wraps a a') (np : ∀ q, a ≠ .place q) : ∀ q, a' ≠ .place q := by
  intro q eq
  cases w <;> (try unfold withDropsOf at eq) <;> (try split at eq) <;> (try cases eq)
  exact np _ rfl

theorem requireInPlace_other (f : Name) {a : Expr} (np : ∀ q, a ≠ .place q) (rest : List Expr) :
    requireInPlace f (a :: rest) = pure () := by
  unfold requireInPlace
  split
  · rename_i heq; simp only [Prod.mk.injEq,List.cons.injEq] at heq; exact absurd heq.2.1 (np _)
  · rfl

theorem tracks_requireInPlace (f : Name) {args args' : List Expr} (ws : WrapsList args args') {s lowered : State}
    (same : Same s lowered) : Tracks Eq (requireInPlace f args) (requireInPlace f args') s lowered := by
  cases ws with
  | nil => unfold requireInPlace; cases inPlaceCallee f <;> exact Tracks.pure same rfl
  | cons w rest =>
    rename_i a a' _ _
    by_cases pl : ∃ q, a = .place q
    · obtain ⟨q,rfl⟩ := pl
      cases w with
      | place wp =>
        unfold requireInPlace
        cases inPlaceCallee f
        · exact Tracks.pure same rfl
        · exact tracks_requireMutable same wp.strip .call
    · have np : ∀ q, a ≠ .place q := fun q eq => pl ⟨q,eq⟩
      rw [requireInPlace_other f np,requireInPlace_other f (w.notPlace np)]
      exact Tracks.pure same rfl

theorem findTy_same {s lowered : State} (same : Same s lowered) (x : Name) :
    (lowered.vars.find? (·.name == x)).map (·.ty) = (s.vars.find? (·.name == x)).map (·.ty) := by
  cases h : visible x s with
  | none =>
    cases g : visible x lowered with
    | none => unfold visible at h g; rw [h,g]
    | some w =>
      obtain ⟨u,found,_,_⟩ := same.bwd _ w g
      rw [h] at found; cases found
  | some v =>
    obtain ⟨w,look,ty,_⟩ := same.fwd _ v h
    unfold visible at h look
    rw [h,look]; simp [ty]

theorem tracks_rejectCalledVar (prog : Program) (f : Name) (typing typing' : CheckM Unit) {s lowered : State}
    (same : Same s lowered) :
    Tracks Eq (rejectCalledVar prog f typing) (rejectCalledVar prog f typing') s lowered := by
  have rel : Relates (fun v w => v.map (·.ty) = w.map (·.ty)) (findVar f) (findVar f) s lowered :=
    ⟨_,_,rfl,rfl,(findTy_same same f).symm⟩
  unfold rejectCalledVar
  refine (rel.tracks same).bind fun v w mid out eq sm _ _ => ?_
  rw [← eq]
  exact tracks_rejectMisfit sm _ _ _
