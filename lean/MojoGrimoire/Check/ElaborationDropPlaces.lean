import MojoGrimoire.Check.ElaborationDropBelow

/-!
The steps of `TypeCleanup.DropBelow` for the checks of places: the check
that a transferred place has an origin of its own, the checks of a place's
indices, one by one and with the place typed first. A wrapping of an index
computes a constant only where the index does, so the wrapping checks the
same constants or none, and outside instantiation those checks change
nothing.
-/

namespace MojoGrimoire.Check.TypeCleanup

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup CallInput
  StoragePreservation

/-- A wrapping is a constant only where the expression it wraps is the same
constant. -/
theorem const_wraps : (e e' : Expr) → Wraps e e' → ∀ k, constInt e' = some k → constInt e = some k
  | .int _, _, .int _, _, h => h
  | .unary op a, _, .unary (a' := a') (pre := pre) (early := early) (post := post) w, k, h => by
    unfold withDropsOf at h
    split at h
    · cases op
      case neg =>
        simp only [constInt] at h ⊢
        obtain ⟨m,hm,rfl⟩ := Option.map_eq_some_iff.mp h
        rw [const_wraps a a' w m hm]; rfl
      all_goals simp [constInt] at h
    · simp [constInt] at h
  | .binary op a b, _, .arith (a' := a') (b' := b') (pre := pre) (early := early) (post := post) _ wa wb, k, h => by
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

theorem inner_const {i j : Expr} (w : WrapsInner i j) (k : Int) (h : constInt j = some k) : constInt i = some k := by
  cases w with
  | plain w => exact const_wraps _ _ w k h
  | after _ _ => simp [constInt] at h

/-- On success, `act` leaves the state `s` as it was. -/
def Stays {α : Type} (act : CheckM α) (s : State) : Prop := ∀ a mid, act.run s = .ok (a,mid) → mid = s

theorem Stays.bind {α β : Type} {act : CheckM α} {k : α → CheckM β} {s : State} (h : Stays act s)
    (next : ∀ a, act.run s = .ok (a,s) → Stays (k a) s) : Stays (act >>= k) s := by
  intro b mid run
  obtain ⟨a,u,ran,rest⟩ := bind_success run
  have e := h a u ran
  subst e
  exact next a ran b mid rest

theorem Stays.pure {α : Type} (a : α) (s : State) : Stays (Pure.pure a : CheckM α) s := by
  intro b mid run; cases run; rfl

theorem stays_instThrow (e : CheckError) (s : State) : Stays (instThrow e) s := by
  intro a mid run
  unfold instThrow instCheck at run
  rw [bind_value (show (get : CheckM State).run s = .ok (s,s) from rfl)] at run
  split at run
  · cases run
  · cases run; rfl

theorem stays_instFail (e : CheckError) (s : State) (phase : s.phase ≠ .inst) : Stays (instRecord (.fail e)) s := by
  intro a mid run
  unfold instRecord at run
  rw [bind_value (show (get : CheckM State).run s = .ok (s,s) from rfl)] at run
  have noinst : (s.phase == .inst) = false := by cases h : s.phase <;> first | rfl | exact False.elim (phase h)
  split at run
  · cases run
  · simp only [noinst,Bool.false_eq_true,ite_false] at run
    cases run; rfl

theorem follows_instThrow {s lowered : State} (same : Same s lowered) (e e' : CheckError) :
    Follows Eq (instThrow e) (instThrow e') s lowered := by
  apply Follows.reads same
  intro a mid run
  refine ⟨stays_instThrow e s a mid run,?_⟩
  have ph : lowered.phase = s.phase := by rw [same.2]
  have ac : lowered.allChecks = s.allChecks := by rw [same.2]
  unfold instThrow instCheck at run ⊢
  rw [bind_value (show (get : CheckM State).run s = .ok (s,s) from rfl)] at run
  rw [bind_value (show (get : CheckM State).run lowered = .ok (lowered,lowered) from rfl),ph,ac]
  split at run
  · cases run
  · rename_i off
    rw [ite_eq_right off]; cases run; rfl

theorem follows_instFail {s lowered : State} (same : Same s lowered) (phase : lowered.phase ≠ .inst)
    (e e' : CheckError) : Follows Eq (instRecord (.fail e)) (instRecord (.fail e')) s lowered := by
  have ph : lowered.phase = s.phase := by rw [same.2]
  apply Follows.reads same
  intro a mid run
  refine ⟨stays_instFail e s (ph ▸ phase) a mid run,?_⟩
  have ac : lowered.allChecks = s.allChecks := by rw [same.2]
  have noinst : (lowered.phase == .inst) = false := by
    cases h : lowered.phase <;> first | rfl | exact False.elim (phase h)
  unfold instRecord at run ⊢
  rw [bind_value (show (get : CheckM State).run s = .ok (s,s) from rfl)] at run
  rw [bind_value (show (get : CheckM State).run lowered = .ok (lowered,lowered) from rfl),ac]
  split at run
  · cases run
  · rename_i off
    simp only [off,noinst,Bool.false_eq_true,ite_false]
    rfl

/-- An action that, on success, leaves the source state as it was follows
doing nothing. -/
theorem Follows.stays {act : CheckM Unit} {s lowered : State} (same : Same s lowered) (h : Stays act s) :
    Follows Eq act (Pure.pure ()) s lowered := by
  intro a mid run
  have e := h a mid run
  subst e
  exact ⟨(),lowered,rfl,same,Frame.refl _,rfl⟩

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

theorem requireOwnOrigin_step (p : Program) (q q' : Place) (w : WrapsPlace q q') {s lowered : State}
    (st : Start p s lowered (releasesPlace q')) (h : DropBelow p (5 * sizeOf q + 1)) :
    Follows Eq (requireOwnOrigin p q) (requireOwnOrigin p q') s lowered := by
  simp only [requireOwnOrigin]
  refine (h.typePlace q q' s lowered (by omega) w st).bind fun _ _ mid out _ same _ _ => ?_
  refine (follows_noOwn same w.strip).bind fun c c' mid1 out1 eqc same1 _ _ => ?_
  subst eqc
  apply Follows.ite
  · intro _; exact follows_throw _ _
  · intro _; exact Follows.pure same1 rfl

theorem checkIndices_step (p : Program) (q q' : Place) (w : WrapsPlace q q') {s lowered : State}
    (st : Start p s lowered (releasesPlace q')) (h : DropBelow p (5 * sizeOf q + 3)) :
    Follows Eq (checkIndices p q) (checkIndices p q') s lowered := by
  simp only [checkIndices]
  exact Follows.typedFirst (h.indicesOf q q' s lowered (by omega) w st)

theorem indicesOf_step (p : Program) (q q' : Place) (w : WrapsPlace q q') {s lowered : State}
    (st : Start p s lowered (releasesPlace q')) (h : DropBelow p (5 * sizeOf q + 2)) :
    Follows Eq (indicesOf p q) (indicesOf p q') s lowered := by
  cases w with
  | var x => simp only [indicesOf]; exact Follows.pure st.same rfl
  | field f w =>
    rename_i a b
    simp only [indicesOf]
    exact h.indicesOf a b s lowered (by drop_bound) w (st.sub fun r m => m)
  | transferred w =>
    rename_i a b
    simp only [indicesOf]
    refine (h.requireOwnOrigin a b s lowered (by drop_bound) w (st.sub fun r m => m)).bind
      fun _ _ mid out _ same frame _ => ?_
    refine (h.indicesOf a b mid out (by drop_bound) w (st.next same frame fun r m => m)).bind
      fun _ _ mid1 out1 _ same1 frame1 _ => ?_
    have quiet := (frame.trans frame1).silent st.quiet
    exact (Follows.reads same1 fun t mid2 run => by
      obtain ⟨stays,low⟩ := transferable_lowered p same1 quiet a run
      exact ⟨stays,SameSuccess.ok (transferable_sameSuccess p w.strip) low⟩).discard
  | index w i =>
    rename_i a b ia ib
    simp only [indicesOf]
    refine (h.indicesOf a b s lowered (by drop_bound) w
      (st.sub fun r m => by simp only [releasesPlace]; exact List.mem_append_left _ m)).bind
        fun _ _ mid out _ same frame _ => ?_
    refine (Follows.reads same fun k mid1 run => by
      cases run; exact ⟨rfl,by show Except.ok (out.changes.length,out) = _; rw [same.2]⟩).bind
        fun k k' mid1 out1 eqk same1 frame1 _ => ?_
    subst eqk
    refine (follows_operandPlace p same1 w.strip).bind fun t t' mid2 out2 eqt same2 frame2 _ => ?_
    subst eqt
    refine (h.checkIndex t ia ib mid2 out2 (by drop_bound) i (st.next same2 (frame.trans (frame1.trans frame2))
      fun r m => by simp only [releasesPlace]; exact List.mem_append_right _ m)).bind
        fun _ _ mid3 out3 _ same3 frame3 _ => ?_
    have quiet := (frame.trans (frame1.trans (frame2.trans frame3))).silent st.quiet
    have phase := (frame.trans (frame1.trans (frame2.trans frame3))).phase st.phase
    refine (follows_subscript p same3 quiet w.strip k).bind fun _ _ mid4 out4 _ same4 frame4 _ => ?_
    have quiet4 := frame4.silent quiet
    have phase4 := frame4.phase phase
    cases hb : constInt ib with
    | none =>
      cases ha : constInt ia with
      | none => exact Follows.pure same4 rfl
      | some c =>
        apply Follows.stays same4
        apply Stays.bind (fun t u run => (type_readonly p a mid4 u t run))
        intro t _
        have ph4 : mid4.phase ≠ .inst := same4.symm.frame.phase phase4
        rcases hn : fixedLength t with _ | n
        all_goals
          simp only [Option.isSome_none,Option.isSome_some,Bool.false_eq_true,ite_false,ite_true]
          repeat' (first
            | split
            | exact Stays.pure _ _
            | exact stays_instThrow _ _
            | exact (stays_instThrow _ _).bind fun _ _ => Stays.pure _ _
            | apply Stays.bind (stays_instThrow _ _); intro _ _
            | apply Stays.bind (stays_instFail _ _ ph4); intro _ _)
    | some c =>
      rw [inner_const i c hb]
      refine (follows_placeTy p same4 w.strip).bind fun t t' mid5 out5 eqt same5 frame5 _ => ?_
      subst eqt
      have ph5 := (frame4.trans frame5).phase phase
      have bound : ∀ n : Nat, ∀ {m o : State}, Same m o →
          Follows Eq (if ↑n ≤ c then instThrow (CheckError.constantIndexOutOfBounds (a.index ia)) else Pure.pure ())
            (if ↑n ≤ c then instThrow (CheckError.constantIndexOutOfBounds (b.index ib)) else Pure.pure ()) m o :=
        fun n m o sm => Follows.ite _ (fun _ => follows_instThrow sm _ _) (fun _ => Follows.pure sm rfl)
      rcases hn : fixedLength t with _ | n
      all_goals
        simp only [Option.isSome_none,Option.isSome_some,Bool.false_eq_true,ite_false,ite_true]
      · apply Follows.ite
        · intro _
          exact (follows_instFail same5 ph5 _ _).bind fun _ _ _ _ _ sm _ _ => Follows.pure sm rfl
        · intro _; exact Follows.pure same5 rfl
      · apply Follows.ite
        · intro _
          exact (follows_instThrow same5 _ _).bind fun _ _ _ _ _ sm _ _ => bound n sm
        · intro _; exact bound n same5

end MojoGrimoire.Check.TypeCleanup
