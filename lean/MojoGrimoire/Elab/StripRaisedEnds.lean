import MojoGrimoire.Elab.RaisedEnds
import MojoGrimoire.Elab.StripEdges

/-!
Ending values where the last operation that may raise returns
(`MojoGrimoire.Elab.endBlock`) only puts destructions into a block.
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

@[simp] theorem stripExpr_endAt (st : Standing) (ds : List Place) (e : Expr) :
    stripExpr (endAt st ds e) = stripExpr e := by
  unfold endAt
  repeat' split
  all_goals simp [stripExpr]

@[simp] theorem stripExpr_endOnceRead (st : Standing) (ds : List Place) (args : List Expr) (e : Expr) :
    stripExpr (endOnceRead st ds args e) = stripExpr e := by
  simp only [endOnceRead, stripExpr_endAt]
  split <;> simp [stripExpr]

mutual
/-- `endIn` changes no operation of an expression. -/
theorem stripExpr_endIn (st : Standing) (ds : List Place) (e : Expr) :
    stripExpr (endIn st ds e) = stripExpr e := by
  match e with
  | .int _ | .num _ | .bool _ | .str _ | .funRef _ => rfl
  | .call _ args =>
    simp only [endIn]
    repeat' split
    all_goals simp [stripExpr, stripExprs_endInArgs st _ args]
  | .method p _ args =>
    simp only [endIn]
    repeat' split
    all_goals simp [stripExpr, stripExprs_endInArgs st _ args, stripPlace_endInPlace st _ p]
  | .callValue _ _ args =>
    simp only [endIn]
    split <;> simp [stripExpr, stripExprs_endInArgs st _ args]
  | .unary _ a =>
    simp only [endIn]
    split <;> simp [stripExpr, stripExpr_endIn st _ a]
  | .binary _ a b =>
    simp only [endIn]
    repeat' split
    all_goals simp [stripExpr, stripExpr_endIn st _ a, stripExpr_endIn st _ b]
  | .withDrops (.binary _ a b) .. =>
    simp only [endIn]
    repeat' split
    all_goals simp [stripExpr, stripExpr_endIn st _ a, stripExpr_endIn st _ b]
  | .withDrops (.int _) .. | .withDrops (.num _) .. | .withDrops (.bool _) .. | .withDrops (.str _) ..
  | .withDrops (.funRef _) .. => simp [endIn, raisesAtOp, turned?, stripExpr]
  | .withDrops (.call f es) .. =>
    have same := stripExpr_endIn st ds (.call f es)
    rw [endIn.eq_7 _ _ _ _ _ _ (by simp)]
    repeat' split
    all_goals simp only [stripExpr_endAt, stripExpr_endOnceRead, stripExpr] at same ⊢
    all_goals exact same
  | .withDrops (.method p m es) .. =>
    have same := stripExpr_endIn st ds (.method p m es)
    rw [endIn.eq_7 _ _ _ _ _ _ (by simp)]
    repeat' split
    all_goals simp only [stripExpr_endAt, stripExpr_endOnceRead, stripExpr] at same ⊢
    all_goals exact same
  | .withDrops (.callValue t c es) .. =>
    have same := stripExpr_endIn st ds (.callValue t c es)
    rw [endIn.eq_7 _ _ _ _ _ _ (by simp)]
    repeat' split
    all_goals simp only [stripExpr_endAt, stripExpr_endOnceRead, stripExpr] at same ⊢
    all_goals exact same
  | .withDrops (.unary op a) .. =>
    have same := stripExpr_endIn st ds (.unary op a)
    rw [endIn.eq_7 _ _ _ _ _ _ (by simp)]
    repeat' split
    all_goals simp only [stripExpr_endAt, stripExpr_endOnceRead, stripExpr] at same ⊢
    all_goals exact same
  | .withDrops (.withDrops a x y z) .. =>
    have same := stripExpr_endIn st ds (.withDrops a x y z)
    rw [endIn.eq_7 _ _ _ _ _ _ (by simp)]
    repeat' split
    all_goals simp only [stripExpr_endAt, stripExpr_endOnceRead, stripExpr] at same ⊢
    all_goals exact same
  | .withDrops (.temp x a) .. =>
    have same := stripExpr_endIn st ds (.temp x a)
    rw [endIn.eq_7 _ _ _ _ _ _ (by simp)]
    repeat' split
    all_goals simp only [stripExpr_endAt, stripExpr_endOnceRead, stripExpr] at same ⊢
    all_goals exact same
  | .withDrops (.list t es) .. =>
    have same := stripExpr_endIn st ds (.list t es)
    rw [endIn.eq_7 _ _ _ _ _ _ (by simp)]
    repeat' split
    all_goals simp only [stripExpr_endAt, stripExpr_endOnceRead, stripExpr] at same ⊢
    all_goals exact same
  | .withDrops (.listInit t es) .. =>
    have same := stripExpr_endIn st ds (.listInit t es)
    rw [endIn.eq_7 _ _ _ _ _ _ (by simp)]
    repeat' split
    all_goals simp only [stripExpr_endAt, stripExpr_endOnceRead, stripExpr] at same ⊢
    all_goals exact same
  | .withDrops (.place p) .. =>
    have same := stripExpr_endIn st ds (.place p)
    rw [endIn.eq_7 _ _ _ _ _ _ (by simp)]
    repeat' split
    all_goals simp only [stripExpr_endAt, stripExpr_endOnceRead, stripExpr] at same ⊢
    all_goals exact same
  | .withDrops (.copy p) .. =>
    have same := stripExpr_endIn st ds (.copy p)
    rw [endIn.eq_7 _ _ _ _ _ _ (by simp)]
    repeat' split
    all_goals simp only [stripExpr_endAt, stripExpr_endOnceRead, stripExpr] at same ⊢
    all_goals exact same
  | .withDrops (.transfer p) .. =>
    have same := stripExpr_endIn st ds (.transfer p)
    rw [endIn.eq_7 _ _ _ _ _ _ (by simp)]
    repeat' split
    all_goals simp only [stripExpr_endAt, stripExpr_endOnceRead, stripExpr] at same ⊢
    all_goals exact same
  | .temp _ a => simp [endIn, stripExpr, stripExpr_endIn st _ a]
  | .list _ es | .listInit _ es => simp [endIn, stripExpr, stripExprs_endInArgs st _ es]
  | .place p | .copy p | .transfer p => simp [endIn, stripExpr, stripPlace_endInPlace st _ p]

/-- The same for a list of expressions. -/
theorem stripExprs_endInArgs (st : Standing) (ds : List Place) (es : List Expr) :
    stripExprs (endInArgs st ds es) = stripExprs es := by
  match es with
  | [] => rfl
  | e :: es =>
    simp only [endInArgs]
    split <;> simp [stripExprs, stripExprs_endInArgs st _ es, stripExpr_endIn st _ e]

/-- The same for a place. -/
theorem stripPlace_endInPlace (st : Standing) (ds : List Place) (p : Place) :
    stripPlace (endInPlace st ds p) = stripPlace p := by
  match p with
  | .var _ => rfl
  | .field p _ | .transferred p => simp [endInPlace, stripPlace, stripPlace_endInPlace st _ p]
  | .index p i =>
    simp only [endInPlace]
    repeat' split
    all_goals simp [stripPlace, stripPlace_endInPlace st _ p, stripExpr_endIn st _ i]
  | .deref _ e => simp [endInPlace, stripPlace, stripExpr_endIn st _ e]
end

theorem stripExpr_keepingOld (p : Place) (e : Expr) : stripExpr (keepingOld p e) = stripExpr e := by
  unfold keepingOld
  split <;> simp [stripExpr]

theorem stripExpr_sparingOld (p : Place) (e : Expr) : stripExpr (sparingOld p e) = stripExpr e := by
  unfold sparingOld
  repeat' split
  all_goals first
    | rfl
    | (dsimp only; split <;> simp [stripExpr])

theorem stripExpr_endBeforeStore (p : Place) (ds : List Place) (e : Expr) :
    stripExpr (endBeforeStore p ds e) = stripExpr e := by
  unfold endBeforeStore
  repeat' split
  all_goals simp only [stripExpr]
  all_goals (split <;> simp [stripExpr_keepingOld])

/-- `endStmt` leaves a statement with no block one, and changes no operation of it. -/
theorem stripStmt_endStmt (st : Standing) (ds : List Place) (old : Bool) (s : Stmt) :
    stripStmt (endStmt st ds old s) = stripStmt s ∧ (Flat.simple s → Flat.simple (endStmt st ds old s)) := by
  unfold endStmt
  split
  case h_7 =>
    dsimp only
    repeat' split
    all_goals simp [stripStmt, Flat.simple, stripExpr_endIn, stripPlace_endInPlace, stripExpr_endBeforeStore, stripExpr_sparingOld]
  all_goals
    repeat' split
    all_goals simp [stripStmt, Flat.simple, stripExpr_endIn, stripExprs_endInArgs]

/-- So it leaves the same with the ways out erased. -/
theorem eraseEdges_endStmt (st : Standing) (ds : List Place) (old : Bool) {s : Stmt} (h : Flat.simple s) :
    eraseEdges [endStmt st ds old s] = eraseEdges [s] := by
  have ⟨same, simple⟩ := stripStmt_endStmt st ds old s
  rw [eraseEdges_simple (simple h), eraseEdges_simple h, same]

/-- `endIn` keeps the way out that a condition stands for, or the way that it takes. -/
theorem head_endIn (st : Standing) (ds : List Place) (c : Expr) :
    edgeOf (endIn st ds c) = edgeOf c ∧ wayOf (endIn st ds c) = wayOf c := by
  have at_ (ds : List Place) (e : Expr) (h : edgeOf e = none ∧ wayOf e = none) :
      edgeOf (endAt st ds e) = none ∧ wayOf (endAt st ds e) = none := by
    unfold endAt
    repeat' split
    all_goals first | exact h | exact ⟨rfl, rfl⟩
  have once (args : List Expr) (e : Expr) (h : edgeOf e = none ∧ wayOf e = none) :
      edgeOf (endOnceRead st ds args e) = none ∧ wayOf (endOnceRead st ds args e) = none := by
    simp only [endOnceRead]
    split
    · exact at_ _ _ h
    all_goals exact at_ _ _ ⟨rfl, rfl⟩
  rw [endIn.eq_def]
  repeat' split
  all_goals first | exact ⟨rfl, rfl⟩ | exact at_ _ _ ⟨rfl, rfl⟩ | exact once _ _ ⟨rfl, rfl⟩ | skip
  all_goals (dsimp only [endAt]; (repeat' split) <;> exact ⟨rfl, rfl⟩)

/-- Ending values early in a block changes nothing else in it. -/
theorem eraseEdges_endBlock (st : Standing) (leaving : List Place) (b : List Stmt) :
    eraseEdges (endBlock st leaving b) = eraseEdges b := by
  match b with
  | [] => simp [endBlock]
  | s :: rest =>
    rw [eraseEdges_cons s rest]
    match s with
    | .ifElse c yes no =>
      simp only [endBlock]
      split
      · rw [eraseEdges_cons, eraseEdges_endBlock _ _ rest]
      · rename_i h
        rw [eraseEdges_cons, eraseEdges_endBlock _ _ rest]
        have ⟨edge, way⟩ := head_endIn st ((onlyRaised yes).filter (onlyRaised no).contains) c
        congr 1
        split
        · rw [eraseEdges_if h, eraseEdges_if h, eraseEdges_endBlock _ _ yes, eraseEdges_endBlock _ _ no]
        · rw [eraseEdges_if (edge.trans h), eraseEdges_if h, way, stripExpr_endIn,
            eraseEdges_endBlock _ _ yes, eraseEdges_endBlock _ _ no]
    | .whileLoop c body =>
      simp only [endBlock]
      rw [eraseEdges_cons, eraseEdges_endBlock _ _ rest, eraseEdges_while, eraseEdges_while,
        eraseEdges_endBlock _ _ body]
    | .ret _ =>
      simp only [endBlock]
      rw [eraseEdges_cons, eraseEdges_endBlock _ _ rest, eraseEdges_endStmt _ _ _ rfl]
    | .pass | .loopExit _ | .drop _ | .dropIfPresent _ | .decl .. | .assign .. | .refDecl .. | .expr _
    | .discard _ | .print _ =>
      simp only [endBlock]
      rw [eraseEdges_cons, eraseEdges_endBlock _ _ rest]
      congr 1
      split
      · rfl
      · exact eraseEdges_endStmt _ _ _ rfl

/-- Elaborating a function body with the ways out in it only inserts drops. -/
theorem stripBlock_withEdges (st : Standing) (p : Program) (sl : Slots) (env : TyEnv) (params : List Place)
    (body : List Stmt) (entry : List Place) :
    stripBlock (withEdges st (fun b => elabBody p sl env params b entry) body) = stripBlock body := by
  unfold withEdges
  split
  · exact stripBlock_elabBody ..
  · rename_i h
    have h : ¬edgedBlock body = true := fun e => h (by simp [e])
    rw [stripBlock_settle]
    show eraseEdges _ = _
    rw [eraseEdges_endBlock]
    simp [elabBody_live, eraseEdges_elabBlock _ st.prog body _ (by simpa using h)]

end MojoGrimoire.Elab
