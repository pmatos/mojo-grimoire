import MojoGrimoire.Check.ElaborationDropUnary

/-!
The step of `TypeCleanup.DropBelow` for an explicit copy `p.copy()`, which
the second pass may wrap in releases. Before it reads `p`, the check types
`p` in the type phase and rejects a copy of `None` (`rejectNoneCopy`), but
a failure of that typing is caught and taken for a type that is not
`None`. So the wrapped check agrees only if its typing fails where the
source's does: the failure half of `Tracks` for typing a place gives that,
and the probe finds the same type in both, a failure included
(`probe_wraps`).
-/

namespace MojoGrimoire.Check.TypeCleanup

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup CallInput
  StoragePreservation

/-- The state in which `inTypePhase` runs its check. -/
def typePhaseOf (s : State) : State := {s with phase := .type, allChecks := false}

theorem inTypePhase_run {α : Type} (x : CheckM α) (s : State) :
    (inTypePhase x).run s = (x.run (typePhaseOf s)).bind
      (fun pair => .ok (pair.1,{pair.2 with phase := s.phase,allChecks := s.allChecks})) := by
  change (x.run (typePhaseOf s)).bind _ = _
  cases x.run (typePhaseOf s) <;> rfl

/-- A start in the type phase, for the same releases. -/
theorem Start.typePhase {p : Program} {s lowered : State} {rs : List Place} (st : Start p s lowered rs) :
    Start p (typePhaseOf s) (typePhaseOf lowered) rs := by
  refine ⟨⟨st.same.1,?_⟩,.inr ⟨rfl,rfl⟩,by simp [typePhaseOf],fun q m => (st.legal q m).extends ?_⟩
  · simp only [typePhaseOf]; rw [st.same.2]
  · exact fun _ v seen => ⟨v,seen,rfl,rfl⟩

/-- The typing probe of a copy, which takes a failure for `unknown`. -/
def copyProbe (p : Program) (q : Place) : CheckM Ty :=
  tryCatch (inTypePhase (do typePlace p q; placeTy p q)) (fun _ => pure .unknown)

/-- The probe of a copy never fails: it gives the type that typing finds,
or `unknown` when typing fails. -/
theorem probe_run (p : Program) (q : Place) (s : State) :
    ∃ t m, (copyProbe p q).run s = .ok (t,m) ∧
      (∀ e, (inTypePhase (do typePlace p q; placeTy p q)).run s = .error e → t = .unknown) ∧
      (∀ t' m', (inTypePhase (do typePlace p q; placeTy p q)).run s = .ok (t',m') → t = t') := by
  unfold copyProbe
  cases h : (inTypePhase (do typePlace p q; placeTy p q)).run s with
  | error e =>
    refine ⟨.unknown,s,?_,fun _ _ => rfl,fun _ _ ok => (by cases ok)⟩
    rw [try_fails _ _ _ _ h]; rfl
  | ok pair =>
    refine ⟨pair.1,pair.2,?_,fun _ err => (by cases err),fun t' m ok => (by cases ok; rfl)⟩
    rw [catch_ok h]

/-- The probe finds the same type at a place and at a wrapping of it. -/
theorem probe_wraps (p : Program) (q q' : Place) (w : WrapsPlace q q') {s lowered : State}
    (st : Start p s lowered (releasesPlace q')) {n : Nat} (h : DropBelow p n) (lt : 5 * sizeOf q < n) {t t' : Ty}
    {m m' : State} (ht : (copyProbe p q).run s = .ok (t,m)) (ht' : (copyProbe p q').run lowered = .ok (t',m')) :
    t' = t := by
  have tr : Tracks Eq (do typePlace p q; placeTy p q) (do typePlace p q'; placeTy p q')
      (typePhaseOf s) (typePhaseOf lowered) :=
    (h.typePlace q q' _ _ lt w st.typePhase).bind fun _ _ _ _ _ same _ _ => tracks_placeTy p same w.strip
  obtain ⟨u,_,hu,fail,ok⟩ := probe_run p q s
  obtain ⟨u',_,hu',fail',ok'⟩ := probe_run p q' lowered
  rw [hu] at ht; rw [hu'] at ht'
  cases ht; cases ht'
  rw [inTypePhase_run] at fail ok
  rw [inTypePhase_run] at fail' ok'
  cases hb : (do typePlace p q; placeTy p q : CheckM Ty).run (typePhaseOf s) with
  | error e =>
    obtain ⟨e',low⟩ := tr.2 e hb
    rw [fail _ (by rw [hb]; rfl),fail' _ (by rw [low]; rfl)]
  | ok pair =>
    obtain ⟨b,out,eq,_,_,low⟩ := tr.1 pair.1 pair.2 hb
    rw [ok pair.1 _ (by rw [hb]; rfl),ok' b _ (by rw [low]; rfl),eq]

theorem noneCopy_run (p : Program) (q : Place) (s : State)
    (pass : (rejectLackedMember p q "copy").run s = .ok ((),s)) :
    (rejectNoneCopy p q (typePlace p q)).run s = ((copyProbe p q).run s).bind fun pair =>
      if pair.1 == .noneType then .error (.unknownAttribute (typeName pair.1) "copy") else .ok ((),s) := by
  change ((rejectLackedMember p q "copy").run s).bind _ = _
  rw [pass]
  change ((copyProbe p q).run s).bind _ = _
  cases (copyProbe p q).run s with
  | error e => rfl
  | ok pair => simp only [Except.bind]; split <;> rfl

/-- The check that a copy is not of `None`, at a place and a wrapping of
it. -/
theorem tracks_noneCopy (p : Program) (q q' : Place) (w : WrapsPlace q q') {s lowered : State}
    (st : Start p s lowered (releasesPlace q')) {n : Nat} (h : DropBelow p n) (lt : 5 * sizeOf q < n) :
    Tracks Eq (rejectNoneCopy p q (typePlace p q)) (rejectNoneCopy p q' (typePlace p q')) s lowered := by
  obtain ⟨t,_,ht,_,_⟩ := probe_run p q s
  obtain ⟨t',_,ht',_,_⟩ := probe_run p q' lowered
  have low := probe_wraps p q q' w st h lt ht ht'
  subst low
  have lacked : rejectLackedMember p q' "copy" = rejectLackedMember p q "copy" := by
    rw [← rejectLackedMember_strip p q', ← w.strip, rejectLackedMember_strip]
  cases pass : (rejectLackedMember p q "copy").run s with
  | error err =>
    have failed : (rejectNoneCopy p q (typePlace p q)).run s = .error err := by
      change ((rejectLackedMember p q "copy").run s).bind _ = _
      rw [pass]; rfl
    have failed' : (rejectNoneCopy p q' (typePlace p q')).run lowered = .error err := by
      change ((rejectLackedMember p q' "copy").run lowered).bind _ = _
      rw [lacked,lacked_same p st.same q,pass]; rfl
    refine ⟨fun a mid run => ?_,fun _ _ => ⟨err,failed'⟩⟩
    rw [failed] at run; cases run
  | ok checked =>
  have here : (rejectLackedMember p q "copy").run s = .ok ((),s) := by
    rw [pass, show checked = ((),s) from Prod.ext rfl
      (rejectLackedMember_readOnly p q _ s checked.2 checked.1 pass)]
  have there : (rejectLackedMember p q' "copy").run lowered = .ok ((),lowered) := by
    rw [lacked,lacked_same p st.same q,here]; rfl
  refine ⟨fun a mid run => ?_,fun e run => ?_⟩
  · rw [noneCopy_run _ _ _ here,ht] at run
    simp only [Except.bind] at run
    split at run
    · cases run
    · rename_i off
      cases run
      refine ⟨(),lowered,rfl,st.same,Frame.refl _,?_⟩
      rw [noneCopy_run _ _ _ there,ht']
      simp only [Except.bind,off,Bool.false_eq_true,ite_false]
  · rw [noneCopy_run _ _ _ here,ht] at run
    simp only [Except.bind] at run
    split at run
    · rename_i on
      refine ⟨.unknownAttribute (typeName t') "copy",?_⟩
      rw [noneCopy_run _ _ _ there,ht']
      simp only [Except.bind,on,ite_true]
    · cases run

theorem readPlace_tracks (p : Program) {s lowered : State} (same : Same s lowered) (quiet : Silent lowered)
    {q q' : Place} (h : stripPlace q = stripPlace q') : Tracks Eq (readPlace p q) (readPlace p q') s lowered := by
  have := tracks_use p true same quiet h
  simpa only [usePlace,ite_true] using this

/-- An explicit copy, wrapped or not, is tracked by its source check. -/
theorem copy_step (p : Program) (asRef late : Bool) (target : Option Place) (scalarArg : Bool) (q q' : Place)
    (pre early post : List Place) (preEmpty : pre = []) (w : WrapsPlace q q') {s lowered : State}
    (st : Start p s lowered (releasesIn (withDropsOf (.copy q') pre early post)))
    (h : DropBelow p (5 * sizeOf (Expr.copy q))) :
    Tracks Eq (checkExprAs p asRef (.copy q) late target scalarArg)
      (checkExprAs p asRef (withDropsOf (.copy q') pre early post) late target scalarArg) s lowered := by
  rw [releases_withDropsOf] at st
  apply tracks_wrapped p asRef late target scalarArg _ _ pre early post (by intro _ _ _ eq; cases eq) rfl
    (by simp [prePlain, preEmpty]) (st.sub fun r m => List.mem_append_left _ m)
  intro l sa
  have st' : Start p s lowered (releasesPlace q') := st.sub fun r m => by
    simp only [releasesIn,List.mem_append]; exact .inr m
  simp only [checkExprAs]
  refine (tracks_noneCopy p q q' w st' h (by drop_bound)).bind fun _ _ mid out _ same frame _ => ?_
  refine (h.checkIndices q q' mid out (by drop_bound) w (st'.next same frame fun r m => m)).bind
    fun _ _ mid1 out1 _ same1 frame1 _ => ?_
  refine (readPlace_tracks p same1 ((frame.trans frame1).silent st.quiet) w.strip).bind
    fun t t' mid2 out2 eqt same2 _ _ => ?_
  subst eqt
  apply Tracks.ite
  · intro _; apply Tracks.ite
    · intro _; exact tracks_throw _ _
    · intro _; exact tracks_throw _ _
  · intro _; exact Tracks.pure same2 rfl

end MojoGrimoire.Check.TypeCleanup
