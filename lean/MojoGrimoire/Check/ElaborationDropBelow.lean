import MojoGrimoire.Check.ElaborationDropFails
import MojoGrimoire.Check.PlaceCases

/-!
The statement of the second-pass induction of #38 (`DropBelow`), the
analogue of `SwapPreservation.SwapBelow`: each function of the expression
checker's mutual block, given a wrapping (`Wraps`) of its argument whose
measure is below `n`, tracks (`Tracks`) its source check from any start
of the same shape that is quiet, outside instantiation and can destroy
every place that the wrapping releases (`Start`). A function that gives
the places an argument is read from gives them up to the releases in their
indices (`Located`), with the same marks. The module also holds the
lookup and the form type of a place that the steps use, and the step for
typing a place.
-/

namespace MojoGrimoire.Check.TypeCleanup

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup CallInput
  StoragePreservation

/-- The places an argument is read from, and the mark after it, with the
releases in their indices erased. -/
def located (r : List Place × Nat) : List Place × Nat := (r.1.map stripPlace,r.2)

/-- The places and marks of the arguments of a call that `checkArgs` gives,
up to the releases in the indices of the places. -/
def Located (a b : List (List Place × Nat)) : Prop := a.map located = b.map located

/-- Each function of the expression checker's mutual block, at a wrapping
of its argument whose measure (`5 * size + level`, as in
`SwapPreservation.SwapBelow`) is below `n`, tracks its source check
(`Tracks`: it follows it, and fails where it fails) from every start that
can destroy what the wrapping releases. -/
structure DropBelow (p : Program) (n : Nat) : Prop where
  expr : ∀ asRef (e e' : Expr) late target scalarArg s lowered, 5 * sizeOf e < n → Wraps e e' →
    Start p s lowered (releasesIn e') →
    Tracks Eq (checkExprAs p asRef e late target scalarArg) (checkExprAs p asRef e' late target scalarArg) s lowered
  typeArg : ∀ (e e' : Expr) s lowered, 5 * sizeOf e + 1 < n → Wraps e e' → Start p s lowered (releasesIn e') →
    Tracks Eq (typeArg p e) (typeArg p e') s lowered
  typeArgs : ∀ (es es' : List Expr) s lowered, 5 * sizeOf es + 2 < n → WrapsList es es' →
    Start p s lowered (releasesList es') → Tracks Eq (typeArgs p es) (typeArgs p es') s lowered
  ownArgs : ∀ (es es' : List Expr) s lowered, 5 * sizeOf es + 2 < n → WrapsList es es' →
    Start p s lowered (releasesList es') → Tracks Eq (ownArgs p es) (ownArgs p es') s lowered
  literalElems : ∀ (es es' : List Expr) s lowered, 5 * sizeOf es + 3 < n → WrapsList es es' →
    Start p s lowered (releasesList es') → Tracks Eq (literalElems p es) (literalElems p es') s lowered
  lenLiteral : ∀ (es es' : List Expr) s lowered, 5 * sizeOf es + 3 < n → WrapsList es es' →
    Start p s lowered (releasesList es') → Tracks Eq (lenLiteral p es) (lenLiteral p es') s lowered
  lenFirst : ∀ (e e' : Expr) s lowered, 5 * sizeOf e + 4 < n → Wraps e e' → Start p s lowered (releasesIn e') →
    Tracks Eq (lenFirst p e) (lenFirst p e') s lowered
  checkOperands : ∀ (es es' : List Expr) s lowered, 5 * sizeOf es + 2 < n → WrapsList es es' →
    Start p s lowered (releasesList es') → Tracks Eq (checkOperands p es) (checkOperands p es') s lowered
  checkIndices : ∀ (q q' : Place) s lowered, 5 * sizeOf q + 3 < n → WrapsPlace q q' →
    Start p s lowered (releasesPlace q') → Tracks Eq (checkIndices p q) (checkIndices p q') s lowered
  indicesOf : ∀ typed (q q' : Place) s lowered, 5 * sizeOf q + 2 < n → WrapsPlace q q' →
    Start p s lowered (releasesPlace q') → Tracks Eq (indicesOf p typed q) (indicesOf p typed q') s lowered
  checkIndex : ∀ base (i j : Expr) s lowered, 5 * sizeOf i + 4 < n → WrapsInner i j → IndexHeld i j →
    Start p s lowered (releasesIn j) → Tracks Eq (checkIndex p base i) (checkIndex p base j) s lowered
  requireOwnOrigin : ∀ (q q' : Place) s lowered, 5 * sizeOf q + 1 < n → WrapsPlace q q' →
    Start p s lowered (releasesPlace q') → Tracks Eq (requireOwnOrigin p q) (requireOwnOrigin p q') s lowered
  typePlace : ∀ (q q' : Place) s lowered, 5 * sizeOf q < n → WrapsPlace q q' →
    Start p s lowered (releasesPlace q') → Tracks Eq (typePlace p q) (typePlace p q') s lowered
  checkArgs : ∀ fit callee load prms (args args' : List Expr) k m s lowered, 5 * sizeOf args + 2 < n →
    WrapsList args args' → Start p s lowered (releasesList args') →
    Tracks Located (checkArgs p fit callee load prms args k m) (checkArgs p fit callee load prms args' k m) s lowered
  checkArg : ∀ fit callee prm load (e e' : Expr) s lowered, 5 * sizeOf e + 3 < n → Wraps e e' →
    Start p s lowered (releasesIn e') →
    Tracks (fun a b => located a = located b) (checkArg p fit callee prm load e) (checkArg p fit callee prm load e')
      s lowered

/-- Proves that a call made by a function of the mutual block has a smaller
measure than the call it is made in. -/
macro "drop_bound" : tactic => `(tactic| (first | (simp <;> omega) | (simp at * <;> omega)))

/-- Looking up a name in two states of the same shape gives bindings with
the same name, declared type and access mode. -/
theorem follows_lookup {s lowered : State} (same : Same s lowered) (x : Name) :
    Follows (fun v w => bindingKey v = bindingKey w) (lookup x) (lookup x) s lowered := by
  intro v mid run
  obtain ⟨seen,e⟩ := lookup_source x s mid v run
  subst mid
  obtain ⟨w,look,ty,access⟩ := same.fwd x v seen
  have nv : v.name = x := by
    change s.vars.find? (·.name == x) = some v at seen
    simpa using List.find?_some seen
  have nw : w.name = x := by
    change lowered.vars.find? (·.name == x) = some w at look
    simpa using List.find?_some look
  refine ⟨w,lowered,?_,same,Frame.refl _,lookup_visible x lowered w look⟩
  simp only [bindingKey,nv,nw,ty,access]

theorem tracks_lookup {s lowered : State} (same : Same s lowered) (x : Name) :
    Tracks (fun v w => bindingKey v = bindingKey w) (lookup x) (lookup x) s lowered :=
  ⟨follows_lookup same x,Fails.back (follows_lookup same.symm x)⟩

/-- The type of a place as an operand, found without reading it, in two
states of the same shape, at a place and a wrapping of it. -/
theorem follows_operandPlace (p : Program) {s lowered : State} (same : Same s lowered) {q q' : Place}
    (h : stripPlace q = stripPlace q') : Follows Eq (operandTy p (.place q)) (operandTy p (.place q')) s lowered := by
  apply Follows.reads same
  intro r mid run
  unfold operandTy at run ⊢
  simp only [operandTy.formTy] at run ⊢
  cases hs : (placeTy p q).run s with
  | ok pair =>
    obtain ⟨t,u⟩ := pair
    have stays : u = s := type_readonly p q s u t hs
    subst stays
    have low : (placeTy p q').run lowered = .ok (t,lowered) := by
      rw [← placeTy_wraps p h]; exact preserves_place p u lowered u q t same.fwd hs
    rw [catch_ok (by rw [StateT.run_bind,hs]; rfl)] at run
    cases run
    exact ⟨rfl,catch_ok (by rw [StateT.run_bind,low]; rfl)⟩
  | error e =>
    rw [try_fails _ _ _ _ (by rw [StateT.run_bind,hs]; rfl)] at run
    cases run
    cases ho : (placeTy p q').run lowered with
    | ok pair =>
      obtain ⟨t,u⟩ := pair
      have stays : u = lowered := type_readonly p q' lowered u t ho
      subst stays
      have back := preserves_place p u s u q' t same.bwd ho
      rw [← placeTy_wraps p h,hs] at back
      cases back
    | error e' =>
      exact ⟨rfl,by rw [try_fails _ _ _ _ (by rw [StateT.run_bind,ho]; rfl)]; rfl⟩

theorem tracks_operandPlace (p : Program) {s lowered : State} (same : Same s lowered) {q q' : Place}
    (h : stripPlace q = stripPlace q') : Tracks Eq (operandTy p (.place q)) (operandTy p (.place q')) s lowered :=
  ⟨follows_operandPlace p same h,Fails.back (follows_operandPlace p same.symm h.symm)⟩

/-- The missing-getter check of a subscript reads only the program, the
receiver's type and the structs resolved in declaration order, which
`Same` keeps, so it is the same check at a wrapping of the place. -/
theorem tracks_rejectMissingGetter (p : Program) {s lowered : State} (same : Same s lowered)
    (t : Option Ty) : Tracks Eq (rejectMissingGetter p t) (rejectMissingGetter p t) s lowered := by
  have res : lowered.resolved = s.resolved := by rw [same.2]
  cases h : missingGetter p s.resolved t with
  | none =>
    have h' : missingGetter p lowered.resolved t = none := by rw [res, h]
    obtain ⟨follows, _⟩ := (Tracks.pure (R := Eq) same (rfl : () = ()) :
      Tracks Eq (pure () : CheckM Unit) (pure ()) s lowered)
    refine ⟨fun a mid run => ?_, fun e run => ?_⟩
    · rw [rejectMissingGetter_none p h] at run
      obtain ⟨b, out, r, sm, fr, low⟩ := follows a mid run
      exact ⟨b, out, r, sm, fr, by rw [rejectMissingGetter_none p h']; exact low⟩
    · rw [rejectMissingGetter_none p h] at run
      cases run
  | some err =>
    have h' : missingGetter p lowered.resolved t = some err := by rw [res, h]
    refine ⟨fun a mid run => ?_, fun _ _ => ⟨err, rejectMissingGetter_some p h'⟩⟩
    rw [rejectMissingGetter_some p h] at run
    cases run

theorem typePlace_step (p : Program) (q q' : Place) (w : WrapsPlace q q') {s lowered : State}
    (st : Start p s lowered (releasesPlace q')) (h : DropBelow p (5 * sizeOf q)) :
    Tracks Eq (typePlace p q) (typePlace p q') s lowered := by
  cases w with
  | var x =>
    simp only [typePlace_var]
    exact (tracks_lookup st.same x).discard
  | field f w =>
    rename_i a b
    simp only [typePlace_field]
    refine (tracks_lacked p st.same w.strip _).bind fun _ _ mid0 out0 _ same0 frame0 _ => ?_
    refine (h.typePlace a b mid0 out0 (by drop_bound) w (st.next same0 frame0 fun r m => m)).bind
      fun _ _ mid out _ same frame _ => ?_
    exact (tracks_placeTy p same (by simp only [stripPlace,w.strip])).discard
  | index w i held =>
    rename_i a b ia ib
    simp only [typePlace_index]
    refine (h.typePlace a b s lowered (by drop_bound) w
      (st.sub fun r m => by simp only [releasesPlace]; exact List.mem_append_left _ m)).bind
        fun _ _ mid out _ same frame _ => ?_
    refine (tracks_placeTy p same w.strip).bind fun t t' mid1 out1 eqt same1 frame1 _ => ?_
    subst eqt
    refine (tracks_rejectMissingGetter p same1 (some t)).bind
      fun _ _ mid2 out2 _ same2 frame2 _ => ?_
    refine (tracks_lift same2 _).bind fun _ _ mid3 out3 _ same3 frame3 _ => ?_
    refine (h.checkIndex (some t) ia ib mid3 out3 (by drop_bound) i held
      ((st.next same3 (frame.trans (frame1.trans (frame2.trans frame3)))) fun r m => by
        simp only [releasesPlace]; exact List.mem_append_right _ m)).bind fun _ _ mid4 out4 _ same4 _ _ => ?_
    exact (tracks_placeTy p same4 (by simp only [stripPlace,w.strip,i.strip])).discard
  | transferred w =>
    rename_i a b
    simp only [typePlace_transferred]
    refine (h.typePlace a b s lowered (by drop_bound) w (st.sub fun r m => m)).bind
      fun _ _ mid out _ same frame _ => ?_
    refine (tracks_placeTy p same w.strip).bind fun t t' mid1 out1 eqt same1 frame1 _ => ?_
    subst eqt
    apply Tracks.ite
    · intro _; exact Tracks.pure same1 rfl
    · intro _
      refine (tracks_noOwn same1 w.strip).bind fun c c' mid2 out2 eqc same2 frame2 _ => ?_
      subst eqc
      rw [split_wraps w.strip]
      apply Tracks.ite
      · intro _; exact tracks_throw _ _
      · intro _
        refine (tracks_lookup same2 _).bind fun v v' mid3 out3 key same3 _ _ => ?_
        have access : v'.access = v.access := by
          simp only [bindingKey,Prod.mk.injEq] at key; exact key.2.2.symm
        rw [access]
        apply Tracks.ite
        · intro _; exact Tracks.pure same3 rfl
        · intro _; exact tracks_throw _ _

end MojoGrimoire.Check.TypeCleanup
