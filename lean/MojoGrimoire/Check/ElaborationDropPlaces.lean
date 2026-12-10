import MojoGrimoire.Check.ElaborationDropBelow

/-!
The steps of `TypeCleanup.DropBelow` for the checks of places: the check
that a transferred place has an origin of its own, the checks of a place's
indices, together and one by one, each indexed place typed before its
index, and whether a place goes through a struct's getter. A constant
operation has no releases and an index's second wrapper needs a hidden
cell, which no constant holds, so a wrapping of an index is a constant
exactly where the index is the same constant, and the wrapping checks the
same constant bounds.
-/

namespace MojoGrimoire.Check.TypeCleanup

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup CallInput
  StoragePreservation

/-- A wrapping is a constant only where the expression it wraps is the same
constant. -/
theorem const_wraps : (e e' : Expr) → Wraps e e' → ∀ k, constInt e' = some k → constInt e = some k
  | .int _, _, .int _, _, h => h
  | .unary op a, _, .unary (a' := a') (pre := pre) (early := early) (post := post) w _, k, h => by
    unfold withDropsOf at h
    split at h
    · cases op
      case neg =>
        simp only [constInt] at h ⊢
        obtain ⟨m,hm,rfl⟩ := Option.map_eq_some_iff.mp h
        rw [const_wraps a a' w m hm]; rfl
      all_goals simp [constInt] at h
    · simp [constInt] at h
  | .binary op a b, _, .arith (a' := a') (b' := b') (pre := pre) (early := early) (post := post) _ wa wb _, k, h => by
    unfold withDropsOf at h
    split at h
    · simp only [constInt] at h ⊢
      cases ha : op.arith with
      | none => simp [ha] at h
      | some f =>
        cases hx : constInt a' with
        | none => simp [ha,hx] at h
        | some x =>
          cases hy : constInt b' with
          | none => simp [ha,hx,hy] at h
          | some y =>
            simp only [ha,hx,hy] at h ⊢
            rw [const_wraps a a' wa x hx,const_wraps b b' wb y hy]
            exact h
    · simp [constInt] at h
  | .binary op a b, _, .logic (a' := a') (b' := b') (pre := pre) (post := post) logic _ _, k, h => by
    unfold withDropsOf at h
    split at h
    · simp only [constInt] at h
      cases op <;> simp_all [BinOp.arith]
    · simp [constInt] at h
  | .bool _, _, .bool _, _, h | .str _, _, .str _, _, h | .place _, _, .place _, _, h
  | .transfer _, _, .transfer _, _, h | .temp _ _, _, .temp _, _, h => by simp [constInt] at h
  | .list .int _, _, .intList _, _, h => by simp [constInt] at h
  | .copy _, _, .copy _, _, h | .call .., _, .call _, _, h | .method .., _, .method _ _, _, h
  | .list .., _, .list _ _, _, h | .listInit .., _, .listInit _, _, h => by
    unfold withDropsOf at h; split at h <;> simp [constInt] at h

/-- A constant has no releases, so its wrapping is the same constant. -/
theorem wraps_const : (e e' : Expr) → Wraps e e' → ∀ k, constInt e = some k → constInt e' = some k
  | .int _, _, .int _, _, h => h
  | .unary op a, _, .unary (a' := a') w bare, k, h => by
    have c : constInt (.unary op a) ≠ none := by rw [h]; simp
    have empty := bare.resolve_left c
    simp only [List.append_eq_nil_iff] at empty
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := empty
    cases op
    case neg =>
      simp only [withDropsOf,List.isEmpty_nil,Bool.and_self,ite_true,constInt] at h ⊢
      obtain ⟨m,hm,rfl⟩ := Option.map_eq_some_iff.mp h
      rw [wraps_const a a' w m hm]; rfl
    all_goals simp [constInt] at h
  | .binary op a b, _, .arith (a' := a') (b' := b') _ wa wb bare, k, h => by
    have c : constInt (.binary op a b) ≠ none := by rw [h]; simp
    have empty := bare.resolve_left c
    simp only [List.append_eq_nil_iff] at empty
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := empty
    simp only [withDropsOf,List.isEmpty_nil,Bool.and_self,ite_true,constInt] at h ⊢
    cases ha : op.arith with
    | none => simp [ha] at h
    | some f =>
      cases hx : constInt a with
      | none => simp [ha,hx] at h
      | some x =>
        cases hy : constInt b with
        | none => simp [ha,hx,hy] at h
        | some y =>
          simp only [ha,hx,hy] at h ⊢
          rw [wraps_const a a' wa x hx,wraps_const b b' wb y hy]
          exact h
  | .binary op a b, _, .logic logic _ _, k, h => by
    simp only [constInt] at h
    cases op <;> simp_all [BinOp.arith]
  | .bool _, _, .bool _, _, h | .str _, _, .str _, _, h | .place _, _, .place _, _, h
  | .transfer _, _, .transfer _, _, h | .temp _ _, _, .temp _, _, h => by simp [constInt] at h
  | .list .int _, _, .intList _, _, h => by simp [constInt] at h
  | .copy _, _, .copy _, _, h | .call .., _, .call _, _, h | .method .., _, .method _ _, _, h
  | .list .., _, .list _ _, _, h | .listInit .., _, .listInit _, _, h => by simp [constInt] at h

/-- A constant holds no hidden cell. -/
theorem const_temps (e : Expr) (h : constInt e ≠ none) : tempsIn e = [] := by
  match e with
  | .int _ => rfl
  | .unary op a =>
    have ha : constInt a ≠ none := by cases op <;> simp_all [constInt]
    simp only [tempsIn]; exact const_temps a ha
  | .binary op a b =>
    have ha : constInt a ≠ none := by intro n; apply h; cases op.arith <;> simp [constInt,n]
    have hb : constInt b ≠ none := by intro n; apply h; cases op.arith <;> simp [constInt,n]
    simp only [tempsIn,const_temps a ha,const_temps b hb]; rfl
  | .bool _ | .str _ | .place _ | .transfer _ | .copy _ | .call .. | .method .. | .list .. | .listInit ..
  | .withDrops .. | .temp .. => simp [constInt] at h

/-- A wrapped index is a constant exactly where the index is the same
constant: the second wrapper is around an index that holds a hidden cell,
which no constant does. -/
theorem inner_const_iff {i j : Expr} (w : WrapsInner i j) (held : IndexHeld i j) : constInt j = constInt i := by
  cases w with
  | plain w =>
    cases hi : constInt i with
    | none =>
      cases hj : constInt j with
      | none => rfl
      | some k => rw [const_wraps _ _ w k hj] at hi; cases hi
    | some k => exact wraps_const _ _ w k hi
  | after due w =>
    have temps := held _ due rfl
    have none : constInt i = none := by
      cases hi : constInt i with
      | none => rfl
      | some k => exact absurd (const_temps i (by rw [hi]; simp)) temps
    rw [none]; rfl
  | placeDrops _ _ => simp [constInt]

theorem follows_instThrow {s lowered : State} (same : Same s lowered) (e e' : CheckError) :
    Follows Eq (instThrow e) (instThrow e') s lowered := by
  apply Follows.reads same
  intro a mid run
  have ph : lowered.phase = s.phase := by rw [same.2]
  have ac : lowered.allChecks = s.allChecks := by rw [same.2]
  unfold instThrow instCheck at run ⊢
  rw [bind_value (show (get : CheckM State).run s = .ok (s,s) from rfl)] at run
  rw [bind_value (show (get : CheckM State).run lowered = .ok (lowered,lowered) from rfl),ph,ac]
  split at run
  · cases run
  · rename_i off
    rw [ite_eq_right off]; cases run; exact ⟨rfl,rfl⟩

theorem tracks_instThrow {s lowered : State} (same : Same s lowered) (e e' : CheckError) :
    Tracks Eq (instThrow e) (instThrow e') s lowered :=
  ⟨follows_instThrow same e e',Fails.back (follows_instThrow same.symm e' e)⟩

theorem follows_instFail {s lowered : State} (same : Same s lowered) (phase : lowered.phase ≠ .inst)
    (e e' : CheckError) : Follows Eq (instRecord (.fail e)) (instRecord (.fail e')) s lowered := by
  have ph : lowered.phase = s.phase := by rw [same.2]
  have ac : lowered.allChecks = s.allChecks := by rw [same.2]
  have noinst : ∀ st : State, st.phase ≠ .inst → (st.phase == .inst) = false := fun st h => by
    cases hp : st.phase <;> first | rfl | exact False.elim (h hp)
  apply Follows.reads same
  intro a mid run
  unfold instRecord at run ⊢
  rw [bind_value (show (get : CheckM State).run s = .ok (s,s) from rfl)] at run
  rw [bind_value (show (get : CheckM State).run lowered = .ok (lowered,lowered) from rfl),ac]
  split at run
  · cases run
  · rename_i off
    simp only [off,noinst s (ph ▸ phase),noinst lowered phase,Bool.false_eq_true,ite_false] at run ⊢
    cases run; exact ⟨rfl,rfl⟩

theorem tracks_instFail {s lowered : State} (same : Same s lowered) (phase : lowered.phase ≠ .inst)
    (e e' : CheckError) : Tracks Eq (instRecord (.fail e)) (instRecord (.fail e')) s lowered :=
  ⟨follows_instFail same phase e e',
    Fails.back (follows_instFail same.symm (by rw [← show lowered.phase = s.phase by rw [same.2]]; exact phase) e' e)⟩

theorem transferable_sameSuccess (p : Program) {a b : Place} (h : stripPlace a = stripPlace b) :
    SameSuccess (requireTransferable p a) (requireTransferable p b) := by
  simp only [requireTransferable,noOwnOrigin,placeTy_wraps p h,split_wraps h,indexed_wraps h]
  apply SameSuccess.bind (SameSuccess.refl _); intro
  apply SameSuccess.bind (SameSuccess.refl _); intro bad
  cases bad with
  | true => intro; rfl
  | false =>
    apply SameSuccess.bind (readPlace_sameSuccess p a b (placeTy_wraps p h) (split_wraps h)); intro t
    apply SameSuccess.bind (SameSuccess.refl _); intro v
    split <;> first | exact SameSuccess.refl _ | intro; rfl

theorem tracks_transferable (p : Program) {s lowered : State} (same : Same s lowered) (quiet : Silent lowered)
    {a b : Place} (h : stripPlace a = stripPlace b) :
    Tracks Eq (requireTransferable p a) (requireTransferable p b) s lowered :=
  Tracks.reads same
    (fun t mid run => by
      obtain ⟨stays,low⟩ := transferable_lowered p same quiet a run
      exact ⟨stays,SameSuccess.ok (transferable_sameSuccess p h) low⟩)
    (fun t mid run => by
      obtain ⟨stays,low⟩ := transferable_lowered p same.symm (same.symm.frame.silent quiet) b run
      exact ⟨stays,SameSuccess.ok (transferable_sameSuccess p h.symm) low⟩)

theorem tracks_mark {s lowered : State} (same : Same s lowered) : Tracks Eq mark mark s lowered :=
  Tracks.reads same
    (fun k mid run => by cases run; exact ⟨rfl,by show Except.ok (lowered.changes.length,lowered) = _; rw [same.2]⟩)
    (fun k mid run => by cases run; exact ⟨rfl,by show Except.ok (s.changes.length,s) = _; rw [same.2]⟩)

theorem requireOwnOrigin_step (p : Program) (q q' : Place) (w : WrapsPlace q q') {s lowered : State}
    (st : Start p s lowered (releasesPlace q')) (h : DropBelow p (5 * sizeOf q + 1)) :
    Tracks Eq (requireOwnOrigin p q) (requireOwnOrigin p q') s lowered := by
  simp only [requireOwnOrigin]
  refine (h.typePlace q q' s lowered (by omega) w st).bind fun _ _ mid out _ same _ _ => ?_
  refine (tracks_noOwn same w.strip).bind fun c c' mid1 out1 eqc same1 _ _ => ?_
  subst eqc
  apply Tracks.ite
  · intro _; exact tracks_throw _ _
  · intro _; exact Tracks.pure same1 rfl

/-- Typing a place's prefix, as a getter's check does, gives the unknown
type where the place cannot be typed, the same in two states of the same
shape. -/
theorem tracks_caughtTy (p : Program) {s lowered : State} (same : Same s lowered) (q : Place) :
    Tracks Eq (tryCatch (placeTy p q) (fun _ => pure Ty.unknown) : CheckM Ty)
      (tryCatch (placeTy p q) (fun _ => pure Ty.unknown)) s lowered := by
  cases hs : (placeTy p q).run s with
  | ok pair =>
    obtain ⟨t, u⟩ := pair
    have stays : u = s := type_readonly p q s u t hs
    subst stays
    obtain ⟨t', out, eqt, _, _, hl⟩ := (tracks_placeTy p same (q := q) (q' := q) rfl).1 t u hs
    subst eqt
    have stays' : out = lowered := type_readonly p q lowered out t hl
    subst stays'
    apply Tracks.reads same
    · intro a mid r; rw [catch_ok hs] at r; cases r; exact ⟨rfl, catch_ok hl⟩
    · intro a mid r; rw [catch_ok hl] at r; cases r; exact ⟨rfl, catch_ok hs⟩
  | error e =>
    obtain ⟨e', hl⟩ := (tracks_placeTy p same (q := q) (q' := q) rfl).2 e hs
    apply Tracks.reads same
    · intro a mid r
      rw [try_fails _ _ _ _ hs] at r; cases r
      exact ⟨rfl, by rw [try_fails _ _ _ _ hl]; rfl⟩
    · intro a mid r
      rw [try_fails _ _ _ _ hl] at r; cases r
      exact ⟨rfl, by rw [try_fails _ _ _ _ hs]; rfl⟩

/-- Whether a place goes through a getter depends only on the types of its
prefixes, the same in two states of the same shape. -/
theorem tracks_throughGetter (p : Program) {s lowered : State} (same : Same s lowered) :
    ∀ q : Place, Tracks Eq (throughGetter p q) (throughGetter p q) s lowered
  | .var _ => by simp only [throughGetter]; exact Tracks.pure same rfl
  | .field q _ => by simp only [throughGetter]; exact tracks_throughGetter p same q
  | .transferred q => by simp only [throughGetter]; exact tracks_throughGetter p same q
  | .index q _ => by
    simp only [throughGetter]
    refine (tracks_caughtTy p same q).bind fun t t' mid out eqt same1 _ _ => ?_
    subst eqt
    exact Tracks.ite _ (fun _ => Tracks.pure same1 rfl) (fun _ => tracks_throughGetter p same1 q)

/-- A wrapping of a place goes through a getter where the place does. -/
theorem throughGetter_wraps (p : Program) {q q' : Place} : WrapsPlace q q' →
    throughGetter p q = throughGetter p q'
  | .var _ => rfl
  | .field _ w | .transferred w => by simp only [throughGetter, throughGetter_wraps p w]
  | .index w _ _ => by simp only [throughGetter, throughGetter_wraps p w, placeTy_wraps p w.strip]

theorem checkIndices_step (p : Program) (q q' : Place) (w : WrapsPlace q q') {s lowered : State}
    (st : Start p s lowered (releasesPlace q')) (h : DropBelow p (5 * sizeOf q + 3)) :
    Tracks Eq (checkIndices p q) (checkIndices p q') s lowered := by
  simp only [checkIndices_eq]
  rw [throughGetter_wraps p w]
  refine (tracks_throughGetter p st.same q').bind fun b b' mid out eqb same frame _ => ?_
  subst eqb
  exact h.indicesOf (!b) q q' mid out (by omega) w (st.next same frame fun r m => m)

theorem indicesOf_step (p : Program) (typed : Bool) (q q' : Place) (w : WrapsPlace q q') {s lowered : State}
    (st : Start p s lowered (releasesPlace q')) (h : DropBelow p (5 * sizeOf q + 2)) :
    Tracks Eq (indicesOf p typed q) (indicesOf p typed q') s lowered := by
  cases w with
  | var x => simp only [indicesOf_atVar]; exact Tracks.pure st.same rfl
  | field f w =>
    rename_i a b
    simp only [indicesOf_atField]
    exact h.indicesOf typed a b s lowered (by drop_bound) w (st.sub fun r m => m)
  | transferred w =>
    rename_i a b
    simp only [indicesOf_transferred]
    refine (h.requireOwnOrigin a b s lowered (by drop_bound) w (st.sub fun r m => m)).bind
      fun _ _ mid out _ same frame _ => ?_
    refine (h.indicesOf typed a b mid out (by drop_bound) w (st.next same frame fun r m => m)).bind
      fun _ _ mid1 out1 _ same1 frame1 _ => ?_
    exact (tracks_transferable p same1 ((frame.trans frame1).silent st.quiet) w.strip).discard
  | index w i held =>
    rename_i a b ia ib
    simp only [indicesOf_index]
    refine (h.indicesOf typed a b s lowered (by drop_bound) w
      (st.sub fun r m => by simp only [releasesPlace]; exact List.mem_append_left _ m)).bind
        fun _ _ mid out _ same frame _ => ?_
    refine (Tracks.ite (typed = true) (fun _ => ?_) (fun _ => Tracks.pure same rfl)).bind
      fun _ _ midT outT _ sameT frameT _ => ?_
    · refine (tracks_placeTy p same w.strip).bind fun t t' mid1 out1 eqt same1 _ _ => ?_
      subst eqt
      exact (tracks_rejectMissingGetter p same1 (some t)).bind
        fun _ _ mid2 out2 _ same2 _ _ => (tracks_lift same2 _).discard
    refine (tracks_operandPlace p sameT w.strip).bind fun t t' mid1 out1 eqt same1 frame1 _ => ?_
    subst eqt
    refine (tracks_rejectMissingGetter p same1 t).bind fun _ _ mid2 out2 _ same2 frame2 _ => ?_
    refine (tracks_mark same2).bind fun k k' mid3 out3 eqk same3 frame3 _ => ?_
    subst eqk
    refine (h.checkIndex t ia ib mid3 out3 (by drop_bound) i held
      (st.next same3 ((frame.trans frameT).trans (frame1.trans (frame2.trans frame3)))
        fun r m => by simp only [releasesPlace]; exact List.mem_append_right _ m)).bind
        fun _ _ mid4 out4 _ same4 frame4 _ => ?_
    have quiet := ((frame.trans frameT).trans (frame1.trans (frame2.trans (frame3.trans frame4)))).silent st.quiet
    have phase := ((frame.trans frameT).trans (frame1.trans (frame2.trans (frame3.trans frame4)))).phase st.phase
    refine (tracks_subscript p same4 quiet w.strip k).bind fun _ _ mid5 out5 _ same5 frame5 _ => ?_
    rw [inner_const_iff i held]
    cases hc : constInt ia with
    | none => exact Tracks.pure same5 rfl
    | some c =>
      refine (tracks_placeTy p same5 w.strip).bind fun t t' mid6 out6 eqt same6 frame6 _ => ?_
      subst eqt
      have ph5 := (frame5.trans frame6).phase phase
      have bound : ∀ n : Nat, ∀ {m o : State}, Same m o →
          Tracks Eq (if ↑n ≤ wrap c then instThrow (CheckError.constantIndexOutOfBounds (a.index ia)) else Pure.pure ())
            (if ↑n ≤ wrap c then instThrow (CheckError.constantIndexOutOfBounds (b.index ib)) else Pure.pure ()) m o :=
        fun n m o sm => Tracks.ite _ (fun _ => tracks_instThrow sm _ _) (fun _ => Tracks.pure sm rfl)
      rcases hn : fixedLength t with _ | n
      all_goals
        simp only [Option.isSome_none,Option.isSome_some,Bool.false_eq_true,ite_false,ite_true]
      · apply Tracks.ite
        · intro _
          exact (tracks_instFail same6 ph5 _ _).bind fun _ _ _ _ _ sm _ _ => Tracks.pure sm rfl
        · intro _; exact Tracks.pure same6 rfl
      · apply Tracks.ite
        · intro _
          exact (tracks_instThrow same6 _ _).bind fun _ _ _ _ _ sm _ _ => bound n sm
        · intro _; exact bound n same6

end MojoGrimoire.Check.TypeCleanup
