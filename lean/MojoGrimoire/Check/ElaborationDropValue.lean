import MojoGrimoire.Check.ElaborationDropFits

/-!
A value argument, at an argument and a wrapping of it (`passExprArg`): it
is a string exactly where the source is, it is located exactly where the
source is, with its origins erased (`locOf_wraps`), its check tracks the
source's, and what it reads late is the source's, erased
(`lateLocs_wraps`). So passing it tracks the source
(`tracks_passExprArg`, `valueArg_tracks`), with the places it is read
from equal once the releases in their indices are erased, and the same
marks.
-/

namespace MojoGrimoire.Check.TypeCleanup

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup CallInput
  StoragePreservation

/-- `act'` tracks `act` when `act'` agrees with a check that tracks it. -/
theorem Tracks.toSame {α β : Type} {R : α → β → Prop} {a : CheckM α} {b c : CheckM β} {s lowered : State}
    (h : Tracks R a b s lowered) (hs : SameSuccess b c) : Tracks R a c s lowered := by
  refine ⟨fun x mid run => ?_,fun e run => ?_⟩
  · obtain ⟨y,out,r,same,frame,low⟩ := h.1 x mid run
    exact ⟨y,out,r,same,frame,SameSuccess.ok hs low⟩
  · obtain ⟨e',low⟩ := h.2 e run
    have eq := hs lowered
    rw [low] at eq
    cases hc : c.run lowered with
    | error e'' => exact ⟨e'',rfl⟩
    | ok v => rw [hc] at eq; cases eq

/-- The induction holds below any smaller measure. -/
theorem DropBelow.mono {p : Program} {n m : Nat} (h : DropBelow p m) (le : n ≤ m) : DropBelow p n where
  expr := fun a b c d f g i j lt => h.expr a b c d f g i j (by omega)
  typeArg := fun a b c d lt => h.typeArg a b c d (by omega)
  typeArgs := fun a b c d lt => h.typeArgs a b c d (by omega)
  ownArgs := fun a b c d lt => h.ownArgs a b c d (by omega)
  literalElems := fun a b c d lt => h.literalElems a b c d (by omega)
  lenLiteral := fun a b c d lt => h.lenLiteral a b c d (by omega)
  lenFirst := fun a b c d lt => h.lenFirst a b c d (by omega)
  checkOperands := fun a b c d lt => h.checkOperands a b c d (by omega)
  checkIndices := fun a b c d lt => h.checkIndices a b c d (by omega)
  indicesOf := fun a b c d lt => h.indicesOf a b c d (by omega)
  checkIndex := fun a b c d f lt => h.checkIndex a b c d f (by omega)
  requireOwnOrigin := fun a b c d lt => h.requireOwnOrigin a b c d (by omega)
  typePlace := fun a b c d lt => h.typePlace a b c d (by omega)
  checkArgs := fun a b c d f g i j k l lt => h.checkArgs a b c d f g i j k l (by omega)
  checkArg := fun a b c d f g i j lt => h.checkArg a b c d f g i j (by omega)

/-- Whether a value argument is a string passed to an overload, which fits
none. -/
def strOverload (e : Expr) (fit : Fit) : Bool := (e matches .str _) && (fit matches .overload _)

theorem passExprArg_eq (p : Program) (fit : Fit) (callee : Name) (prm : Param) (e : Expr)
    (check : Bool → CheckM Ty) (mutableTransfer : CheckM Unit) :
    passExprArg p fit callee prm e check mutableTransfer = (do
      if strOverload e fit then throw (fit.misfit (CheckError.typeMismatch prm.ty .str))
      if prm.conv == .out || prm.conv == .deinit then throw (CheckError.invalidConvention callee)
      match ← if passedByValue p prm then pure none else locOf p e with
      | some (os, mq) =>
        expectArg fit prm.ty (← check true)
        if prm.conv == .mutable && !mq then
          throw (fit.misfit (CheckError.immutablePlace (os.headD (.var callee))))
        pure (os, ← mark)
      | none =>
        if prm.conv == .mutable then
          mutableTransfer
          throw (notPlaceError p fit callee e)
        resultCopyLast e fit prm.ty check (returnsRef p e)
        let k ← mark
        pure (← lateLocs p e, k)) := rfl

theorem strOverload_wraps {e e' : Expr} (w : Wraps e e') (fit : Fit) : strOverload e' fit = strOverload e fit := by
  cases w <;> first | rfl | (unfold withDropsOf; split <;> rfl)

/-- A wrapping of an argument that is neither a place nor a list literal
is neither. -/
theorem Wraps.value {e e' : Expr} (w : Wraps e e') (np : ∀ q, e ≠ .place q) (nl : ∀ t es, e ≠ .list t es) :
    (∀ q, e' ≠ .place q) ∧ ∀ t es, e' ≠ .list t es := by
  cases w <;> first
    | exact absurd rfl (np _)
    | exact absurd rfl (nl _ _)
    | (constructor <;> intros <;> intro h <;> first | cases h | (unfold withDropsOf at h; split at h <;> cases h))

theorem tracks_throwBind {α β γ δ : Type} {R : γ → δ → Prop} (err err' : CheckError) (k : α → CheckM γ)
    (k' : β → CheckM δ) {s lowered : State} :
    Tracks R ((throw err : CheckM α) >>= k) ((throw err' : CheckM β) >>= k') s lowered :=
  ⟨fun _ _ run => (by cases run),fun _ _ => ⟨err',rfl⟩⟩

/-- Passing a value argument and a wrapping of it, given that the
argument is a string exactly where the wrapping is, that each is located
alike, and that their checks, their checks of a transfer passed `mut` and
what they read late track. -/
theorem tracks_passExprArg (p : Program) (fit : Fit) (callee : Name) (prm : Param) {e e' : Expr}
    {check check' : Bool → CheckM Ty} {mt mt' : CheckM Unit} {s lowered : State} (same : Same s lowered)
    (str : strOverload e' fit = strOverload e fit)
    (loc : Relates LocRel (locOf p e) (locOf p e') s lowered)
    (chk : ∀ mid out, Same mid out → Frame lowered out → ∀ b, Tracks Eq (check b) (check' b) mid out)
    (moves : ∀ mid out, Same mid out → Frame lowered out → Tracks Eq mt mt' mid out)
    (late : ∀ mid out, Same mid out → Relates StripEq (lateLocs p e) (lateLocs p e') mid out) :
    Tracks (fun a b => located a = located b) (passExprArg p fit callee prm e check mt)
      (passExprArg p fit callee prm e' check' mt') s lowered := by
  rw [passExprArg_eq,passExprArg_eq,str]
  simp only [pure_bind]
  apply Tracks.ite
  · intro _; exact tracks_throwBind _ _ _ _
  intro _
  apply Tracks.ite
  · intro _; exact tracks_throwBind _ _ _ _
  intro _
  have cont : ∀ r r' mid out, LocRel r r' → Same mid out → Frame lowered out →
      Tracks (fun a b => located a = located b)
        (match r with
          | some (os, mq) => do
            expectArg fit prm.ty (← check true)
            if prm.conv == .mutable && !mq then
              throw (fit.misfit (CheckError.immutablePlace (os.headD (.var callee))))
            pure (os, ← mark)
          | none => do
            if prm.conv == .mutable then
              mt
              throw (notPlaceError p fit callee e)
            resultCopyLast e fit prm.ty check (returnsRef p e)
            let k ← mark
            pure (← lateLocs p e, k))
        (match r' with
          | some (os, mq) => do
            expectArg fit prm.ty (← check' true)
            if prm.conv == .mutable && !mq then
              throw (fit.misfit (CheckError.immutablePlace (os.headD (.var callee))))
            pure (os, ← mark)
          | none => do
            if prm.conv == .mutable then
              mt'
              throw (notPlaceError p fit callee e')
            resultCopyLast e' fit prm.ty check' (returnsRef p e')
            let k ← mark
            pure (← lateLocs p e', k)) mid out := by
    intro r r' mid out rel same1 frame1
    rcases rel.cases with ⟨rfl,rfl⟩ | ⟨os,os',mq,rfl,rfl,hos⟩
    · dsimp only
      apply Tracks.ite
      · intro _
        exact (moves mid out same1 frame1).bind fun _ _ _ _ _ _ _ _ => tracks_throw _ _
      · intro _
        refine (tracks_resultCopyLast fit prm.ty _ _ (chk mid out same1 frame1 false)).bind
          fun _ _ mid2 out2 _ same2 frame2 _ => ?_
        refine (tracks_mark same2).bind fun k k' _ _ eqk same3 _ _ => ?_
        subst eqk
        exact ((late _ _ same3).tracks same3).bind fun l l' _ _ hl same4 _ _ =>
          Tracks.pure same4 (by simp only [located]; rw [hl])
    · dsimp only
      refine (chk mid out same1 frame1 true).bind fun u u' mid2 out2 equ same2 _ _ => ?_
      subst equ
      refine (tracks_expectArg same2 fit prm.ty u).bind fun _ _ mid3 out3 _ same3 _ _ => ?_
      apply Tracks.ite
      · intro _; exact tracks_throwBind _ _ _ _
      · intro _
        exact (tracks_mark same3).bind fun k k' _ _ eqk same4 _ _ => by
          subst eqk; exact Tracks.pure same4 (by simp only [located]; rw [hos])
  apply Tracks.ite
  · intro _; exact cont none none s lowered rfl same (Frame.refl _)
  · intro _
    exact (loc.tracks same).bind fun r r' mid out rel same1 frame1 _ => cont r r' mid out rel same1 frame1

theorem mutableTransfer_other (p : Program) {e : Expr} (h : ∀ q, e ≠ .transfer q) : mutableTransfer p e = pure () := by
  unfold mutableTransfer
  split
  · exact absurd rfl (h _)
  · rfl

theorem tracks_mutableTransfer (p : Program) {e e' : Expr} (w : Wraps e e') {s lowered : State}
    (st : Start p s lowered (releasesIn e')) (h : DropBelow p (5 * sizeOf e + 3)) :
    Tracks Eq (mutableTransfer p e) (mutableTransfer p e') s lowered := by
  by_cases tr : ∃ q, e = .transfer q
  · obtain ⟨q,rfl⟩ := tr
    cases w with
    | transfer w =>
      rename_i q'
      unfold mutableTransfer
      dsimp only
      refine (h.requireOwnOrigin q q' s lowered (by simp; omega) w st).bind fun _ _ mid out _ same _ _ => ?_
      rw [placeMutable_wraps w.strip]
      exact ((placeMutable_agrees same q).relates.tracks same).bind fun b b' _ _ eq same1 _ _ => by
        subst eq; exact Tracks.ite _ (fun _ => Tracks.pure same1 rfl) (fun _ => tracks_throw _ _)
  · have other : ∀ q, e' ≠ .transfer q := by
      intro q eq
      cases w <;> first
        | exact tr ⟨_,rfl⟩
        | cases eq
        | (unfold withDropsOf at eq; split at eq <;> cases eq)
    rw [mutableTransfer_other p (fun q eq => tr ⟨q,eq⟩),mutableTransfer_other p other]
    exact Tracks.pure st.same rfl

/-- A value argument, neither a place nor a list literal, tracks a
wrapping of it. -/
theorem valueArg_tracks (p : Program) (fit : Fit) (callee : Name) (prm : Param) (load : ArgLoad) {e e' : Expr}
    (w : Wraps e e') (np : ∀ q, e ≠ .place q) (nl : ∀ t es, e ≠ .list t es) {s lowered : State}
    (st : Start p s lowered (releasesIn e')) (h : DropBelow p (5 * sizeOf e + 3)) :
    Tracks (fun a b => located a = located b) (checkArg p fit callee prm load e) (checkArg p fit callee prm load e')
      s lowered := by
  obtain ⟨np',nl'⟩ := w.value np nl
  rw [checkArg_value p fit callee prm load np nl,checkArg_value p fit callee prm load np' nl']
  exact tracks_passExprArg p fit callee prm st.same (strOverload_wraps w fit) (locOf_wraps st.same p w)
    (fun mid out same frame b => h.expr b e e' _ none _ mid out (by omega) w (st.next same frame fun _ m => m))
    (fun mid out same frame => tracks_mutableTransfer p w (st.next same frame fun _ m => m) h)
    (fun mid out same => lateLocs_wraps same p w)

end MojoGrimoire.Check.TypeCleanup
