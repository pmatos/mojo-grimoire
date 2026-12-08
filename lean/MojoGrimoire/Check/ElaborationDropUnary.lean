import MojoGrimoire.Check.ElaborationDropOperand

/-!
The step of `TypeCleanup.DropBelow` for a unary operation, which the second
pass may wrap in releases. Releases around an operation that is neither a
call nor a binary operation run after it, the ones before it included, and
in a quiet state outside instantiation they keep the shape when the places
are destructible (`end_target`), and a failure of the operation is a
failure of the wrapped one. Inside, the operation's misfit comes from its
operand's form (`tracks_operandTy`), and a wrapped operand is a `__bool__`
test exactly where the source operand is one (`boolTestOf`), so the check
of the test's result agrees with the source's, a rejection included.
-/

namespace MojoGrimoire.Check.TypeCleanup

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup CallInput
  StoragePreservation

theorem cleanup_plain (p : Program) (e : Expr) (late : Bool) (target : Option Place) (pre post : List Place)
    (inner : Bool → CheckM Ty) (nocall : noCall e = true) :
    checkCleanup p e late target pre post inner =
      (do let t ← inner false; checkPreCall p e pre target; endDrops p post t) := by
  cases e <;> simp only [noCall,Bool.false_eq_true] at nocall <;> simp [checkCleanup]

/-- Releases around an operation that is neither a call nor a binary
operation: whatever its unwrapped check gives, the wrapped one gives once
the releases are destructible. -/
theorem follows_wrapped (p : Program) (asRef late : Bool) (target : Option Place) (scalarArg : Bool) (e e' : Expr)
    (pre early post : List Place) (plain : ∀ op a b, e' ≠ .binary op a b) (nocall : noCall e' = true)
    (plainPre : prePlain pre e' = true)
    {s lowered : State} (st : Start p s lowered (pre ++ early ++ post))
    (inner : ∀ l sa, Follows Eq (checkExprAs p asRef e late target scalarArg) (checkExprAs p asRef e' l target sa)
      s lowered) :
    Follows Eq (checkExprAs p asRef e late target scalarArg)
      (checkExprAs p asRef (withDropsOf e' pre early post) late target scalarArg) s lowered := by
  unfold withDropsOf
  split
  · exact inner late scalarArg
  · rw [checkExprAs.eq_22 _ _ _ _ _ _ _ _ _ (fun op a b h => plain op a b h)]
    intro t mid run
    obtain ⟨t',out,eqt,same,frame,low⟩ := inner false false t mid run
    subst eqt
    have quiet := frame.silent st.quiet
    have phase := frame.phase st.phase
    obtain ⟨out1,same1,ran1⟩ := end_target p out pre .noneType none quiet phase
      (.inl fun q m => (st.legal q (by simp only [List.mem_append]; exact .inl (.inl m))).extends frame.extends)
    obtain ⟨out2,same2,ran2⟩ := end_target p out1 (early ++ post) t none (same1.frame.silent quiet)
      (same1.frame.phase phase) (.inl fun q m => (st.legal q (by
        simp only [List.mem_append] at m ⊢; rcases m with m | m
        · exact .inl (.inr m)
        · exact .inr m)).extends (frame.trans same1.frame).extends)
    refine ⟨t,out2,rfl,same.trans (same1.trans same2),frame.trans (same1.trans same2).frame,?_⟩
    rw [cleanup_plain p e' late target pre (early ++ post) _ nocall,bind_value low,pre_noCall p e' pre target plainPre,bind_value (bind_value ran1)]
    exact ran2

theorem tracks_wrapped (p : Program) (asRef late : Bool) (target : Option Place) (scalarArg : Bool) (e e' : Expr)
    (pre early post : List Place) (plain : ∀ op a b, e' ≠ .binary op a b) (nocall : noCall e' = true)
    (plainPre : prePlain pre e' = true)
    {s lowered : State} (st : Start p s lowered (pre ++ early ++ post))
    (inner : ∀ l sa, Tracks Eq (checkExprAs p asRef e late target scalarArg) (checkExprAs p asRef e' l target sa)
      s lowered) :
    Tracks Eq (checkExprAs p asRef e late target scalarArg)
      (checkExprAs p asRef (withDropsOf e' pre early post) late target scalarArg) s lowered := by
  refine ⟨follows_wrapped p asRef late target scalarArg e e' pre early post plain nocall plainPre st fun l sa => (inner l sa).1,
    fun err run => ?_⟩
  unfold withDropsOf
  split
  · exact (inner late scalarArg).2 err run
  · rw [checkExprAs.eq_22 _ _ _ _ _ _ _ _ _ (fun op a b h => plain op a b h),
      cleanup_plain p e' late target pre (early ++ post) _ nocall]
    obtain ⟨e',low⟩ := (inner false false).2 err run
    exact ⟨e',by rw [StateT.run_bind,low]; rfl⟩

theorem rejectAfter_fails {α : Type} (typing : CheckM Unit) (err : CheckError) (s : State) :
    ∃ e, (rejectAfter typing err : CheckM α).run s = .error e := by
  unfold rejectAfter
  cases ht : (inTypePhase typing).run s with
  | error e => exact ⟨e,by rw [StateT.run_bind,ht]; rfl⟩
  | ok pair => exact ⟨err,by rw [bind_value ht]; rfl⟩

theorem tracks_rejectMisfit {s lowered : State} (same : Same s lowered) (m : Option CheckError)
    (typing typing' : CheckM Unit) : Tracks Eq (rejectMisfit m typing) (rejectMisfit m typing') s lowered := by
  cases m with
  | none => simp only [rejectMisfit]; exact Tracks.pure same rfl
  | some err =>
    refine ⟨fun a mid run => ?_,fun _ _ => by simp only [rejectMisfit]; exact rejectAfter_fails typing' err lowered⟩
    simp only [rejectMisfit,rejectAfter] at run
    obtain ⟨_,_,_,thrown⟩ := bind_success run
    cases thrown

theorem follows_folded {s lowered : State} (same : Same s lowered) :
    Follows Eq rejectFolded rejectFolded s lowered := by
  apply Follows.reads same
  intro a mid run
  have folds : lowered.folds = s.folds := by rw [same.2]
  unfold rejectFolded at run ⊢
  rw [bind_value (show (get : CheckM State).run s = .ok (s,s) from rfl)] at run
  rw [bind_value (show (get : CheckM State).run lowered = .ok (lowered,lowered) from rfl),folds]
  split at run
  · cases run
  · rename_i off
    rw [ite_eq_right off]; cases run; exact ⟨rfl,rfl⟩

theorem tracks_folded {s lowered : State} (same : Same s lowered) : Tracks Eq rejectFolded rejectFolded s lowered :=
  ⟨follows_folded same,Fails.back (follows_folded same.symm)⟩

/-- A wrapping is a `__bool__` test exactly where the expression it wraps
is. -/
theorem boolTest_wraps {a a' : Expr} (w : Wraps a a') : (boolTestOf a').isSome = (boolTestOf a).isSome := by
  cases w with
  | call ws =>
    rename_i f args args' pre early post
    have plain : (boolTestOf (.call f args')).isSome = (boolTestOf (.call f args)).isSome := by
      cases ws with
      | nil => rfl
      | cons _ rest =>
        cases rest with
        | nil => simp only [boolTestOf,boolTest]; split <;> rfl
        | cons _ _ => rfl
    unfold withDropsOf; split
    · exact plain
    · exact plain
  | copy _ | method _ _ | unary _ _ | arith _ _ _ _ | logic _ _ _ | list _ _ | listInit _ =>
    unfold withDropsOf; split <;> rfl
  | int _ | bool _ | str _ | place _ | transfer _ | temp _ | intList _ => rfl

theorem methodUnary_wraps (p : Program) (op : UnOp) {a a' : Expr} (w : Wraps a a') (ta : Ty) :
    methodUnaryTy p op a' ta = methodUnaryTy p op a ta := by
  unfold methodUnaryTy; rw [boolTest_wraps w]

/-- A unary operation, wrapped or not, is tracked by its source check. -/
theorem unary_step (p : Program) (asRef late : Bool) (target : Option Place) (scalarArg : Bool) (op : UnOp)
    (a a' : Expr) (pre early post : List Place) (w : Wraps a a') {s lowered : State}
    (st : Start p s lowered (releasesIn (withDropsOf (.unary op a') pre early post)))
    (h : DropBelow p (5 * sizeOf (Expr.unary op a))) :
    Tracks Eq (checkExprAs p asRef (.unary op a) late target scalarArg)
      (checkExprAs p asRef (withDropsOf (.unary op a') pre early post) late target scalarArg) s lowered := by
  rw [releases_withDropsOf] at st
  apply tracks_wrapped p asRef late target scalarArg _ _ pre early post (by intro _ _ _ eq; cases eq) rfl (by simp [prePlain, noCall])
    (st.sub fun q m => List.mem_append_left _ m)
  intro l sa
  have st' : Start p s lowered (releasesIn a') := st.sub fun q m => by
    simp only [releasesIn,List.mem_append]; exact .inr m
  simp only [checkExprAs]
  refine (tracks_operandTy p st.same w).bind fun m m' mid out eqm same frame _ => ?_
  subst eqm
  refine (tracks_rejectMisfit same _ _ _).bind fun _ _ mid1 out1 _ same1 frame1 _ => ?_
  refine (h.expr (op != .neg) a a' false none false mid1 out1 (by drop_bound) w
    (st'.next same1 (frame.trans frame1) fun q m => m)).bind fun ta ta' mid2 out2 eqt same2 _ _ => ?_
  subst eqt
  have last : ∀ {m o : State}, Same m o →
      Tracks Eq (lift (methodUnaryTy p op a ta)) (lift (methodUnaryTy p op a' ta)) m o := by
    intro m o sm
    rw [methodUnary_wraps p op w ta]
    exact tracks_lift sm _
  apply Tracks.ite
  · intro _; exact (tracks_folded same2).bind fun _ _ _ _ _ same3 _ _ => last same3
  · intro _; exact last same2

end MojoGrimoire.Check.TypeCleanup
