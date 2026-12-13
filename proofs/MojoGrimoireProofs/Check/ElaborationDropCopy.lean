import MojoGrimoireProofs.Check.ElaborationDropUnary

/-!
The step of `TypeCleanup.DropBelow` for an explicit copy `p.copy()`.
The type of the place depends only on its path, ignoring the expressions
in its indices. If this gives `None`, the copy fails in both programs
whatever errors the indices contain. Otherwise each program checks the
indices once before reading the place.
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

/-- A wrapping leaves the type lookup unchanged. A missing copy method
rejects both programs, even when typing the indices fails first. -/
theorem tracks_noneCopy (p : Program) (q q' : Place) (w : WrapsPlace q q') {s lowered : State}
    (same : Same s lowered) :
    Tracks Eq (rejectNoneCopy p q (typePlace p q)) (rejectNoneCopy p q' (typePlace p q')) s lowered := by
  unfold rejectNoneCopy
  refine (tracks_tryCatch_const same (tracks_placeTy p same w.strip)).bind fun t t' _ _ eq same' _ _ => ?_
  subst eq
  exact tracks_rejectMisfit same' _ _ _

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
  refine (tracks_noneCopy p q q' w st'.same).bind fun _ _ mid out _ same frame _ => ?_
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
