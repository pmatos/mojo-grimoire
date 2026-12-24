import MojoGrimoire.Elab.Strip

/-!
Erasing the destructions of a body that was elaborated with the ways out of
each statement that may raise (`MojoGrimoire.Elab.withEdges`) gives the body:
the branches that stand for those ways leave nothing but destructions.
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

/-- Destroying values around an operation leaves its wrapper, which is no way out of a statement. -/
theorem edgeOf_elabWrapped (ctx : Ctx) (w : Expr) (pre early post after held due : List Place) :
    edgeOf (elabWrapped ctx w pre early post after held due).out = none := by
  cases w with
  | place p => cases p <;> simp only [elabWrapped, elemPlan, getterPlan, elemOut] <;> (repeat' split) <;> rfl
  | _ => simp only [elabWrapped] <;> (repeat' split) <;> rfl

/-- Elaborating the condition of an `if` keeps the way out that it stands for. -/
theorem edgeOf_elabExpr (ctx : Ctx) (c : Expr) (after : List Place) :
    edgeOf (elabExpr ctx true c after).out = edgeOf c := by
  cases c with
  | withDrops w => simp only [elabExpr]; exact edgeOf_elabWrapped ..
  | binary op a b =>
    cases h : shortCircuit op a
    · simp only [elabExpr, h, Bool.false_eq_true, ↓reduceIte, Elaborated.op, Elaborated.opAt, withDropsOf] <;>
        (repeat' split) <;> rfl
    · simp only [elabExpr, h, ↓reduceIte]
  | _ => simp only [elabExpr, Elaborated.op, Elaborated.opAt, withDropsOf] <;> (repeat' split) <;> rfl

/-- The block `b` without its branches for ways out and without its destructions. -/
def eraseEdges (b : List Stmt) : List Stmt := stripBlock (clearEdges b)

theorem clearEdges_append (a b : List Stmt) : clearEdges (a ++ b) = clearEdges a ++ clearEdges b := by
  induction a with
  | nil => simp [clearEdges]
  | cons s rest ih => simp [clearEdges, ih]

@[simp] theorem eraseEdges_nil : eraseEdges [] = [] := by simp [eraseEdges, clearEdges, stripBlock]

@[simp] theorem eraseEdges_append (a b : List Stmt) : eraseEdges (a ++ b) = eraseEdges a ++ eraseEdges b := by
  simp [eraseEdges, clearEdges_append, stripBlock_append]

theorem eraseEdges_cons (s : Stmt) (b : List Stmt) : eraseEdges (s :: b) = eraseEdges [s] ++ eraseEdges b := by
  rw [← eraseEdges_append]; rfl

/-- A statement with no block is erased as before. -/
theorem eraseEdges_simple {s : Stmt} (h : Flat.simple s) : eraseEdges [s] = stripStmt s := by
  cases s <;> first | contradiction | simp [eraseEdges, clearEdges, clearEdge, stripBlock]

/-- A block of drops leaves nothing. -/
theorem eraseEdges_of_drops (l : List Stmt) (h : ∀ s ∈ l, isDrop s = true) : eraseEdges l = [] := by
  induction l with
  | nil => simp
  | cons s rest ih =>
    rw [eraseEdges_cons, ih fun x hx => h x (List.mem_cons_of_mem _ hx)]
    have hs := h s List.mem_cons_self
    cases s <;> simp_all [isDrop, eraseEdges, clearEdges, clearEdge, stripBlock, stripStmt]

/-- Dropped slots leave nothing. -/
@[simp] theorem eraseEdges_drops (owned d : List Place) (ifPresent : Place → Bool) :
    eraseEdges (drops owned d ifPresent) = [] := by
  apply eraseEdges_of_drops
  intro s hs
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hs
  split <;> rfl

@[simp] theorem eraseEdges_dropGroups (owned : List Place) (ifPresent : Place → Bool)
    (kept : List (List Place)) (d : List Place) : eraseEdges (dropGroups owned ifPresent kept d) = [] := by
  induction kept generalizing d with
  | nil => exact eraseEdges_drops ..
  | cons k rest ih => simp [dropGroups, ih]

@[simp] theorem eraseEdges_dropsAfter (ctx : Ctx) (kept : List (List Place)) (d : List Place)
    (ifPresent : Place → Bool) : eraseEdges (dropsAfter ctx kept d ifPresent) = [] :=
  eraseEdges_dropGroups ..

/-- An `if` that stands for no way out keeps its branches. -/
theorem eraseEdges_if {c : Expr} (h : edgeOf c = none) (a b : List Stmt) :
    eraseEdges [.ifElse c a b] = eraseCopy (wayOf c) (stripExpr c) (eraseEdges a) (eraseEdges b) := by
  simp [eraseEdges, clearEdges, clearEdge, h, stripBlock, stripStmt]

theorem eraseEdges_while (c : Expr) (b : List Stmt) :
    eraseEdges [.whileLoop c b] = [.whileLoop (stripExpr c) (eraseEdges b)] := by
  simp [eraseEdges, clearEdges, clearEdge, stripBlock, stripStmt]

/-- One that does leaves nothing. -/
theorem eraseEdges_way {c : Expr} (h : (edgeOf c).isSome) (a b : List Stmt) :
    eraseEdges [.ifElse c a b] = [] := by
  cases hc : edgeOf c with
  | none => simp [hc] at h
  | some k =>
    cases k
    · simp [eraseEdges, clearEdges, clearEdge, hc, stripBlock]
    · simp only [eraseEdges, clearEdges, clearEdge, hc, List.append_nil]
      apply stripBlock_of_drops
      intro s hs
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hs
      rfl

theorem eraseEdges_spareFor (K : List Place) (s : Stmt) : eraseEdges [spareFor K s] = eraseEdges [s] := by
  unfold spareFor
  split
  · rename_i a b
    have lead := eraseEdges_of_drops (b.takeWhile isDrop) (fun _ hx => takeWhile_holds _ _ _ hx)
    have whole : eraseEdges b = eraseEdges (b.dropWhile isDrop) :=
      calc eraseEdges b = eraseEdges (b.takeWhile isDrop ++ b.dropWhile isDrop) := by
            rw [List.takeWhile_append_dropWhile]
        _ = eraseEdges (b.dropWhile isDrop) := by rw [eraseEdges_append, lead, List.nil_append]
    have h : edgeOf (.call "$try" []) = none := rfl
    rw [eraseEdges_if h, eraseEdges_if h, eraseEdges_append, whole,
      eraseEdges_of_drops _ (fun _ hx => takeWhile_holds _ _ _ (List.mem_filter.mp hx).1), List.nil_append]
  · rfl

theorem eraseEdges_map_spareFor (K : List Place) (b : List Stmt) :
    eraseEdges (b.map (spareFor K)) = eraseEdges b := by
  induction b with
  | nil => rfl
  | cons s rest ih => rw [List.map_cons, eraseEdges_cons, eraseEdges_spareFor, ih, ← eraseEdges_cons]

/-- The copies of a cleanup erase to one block when each of them does. -/
theorem eraseEdges_wayCopies {b normal : List Stmt} (ws : List (Way × List Stmt))
    (hn : eraseEdges normal = b) (h : ∀ p ∈ ws, eraseEdges p.2 = b) :
    eraseEdges (wayCopies ws normal) = b := by
  induction ws with
  | nil => exact hn
  | cons p rest ih =>
    have hr := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    have hp := h p List.mem_cons_self
    show eraseEdges [.ifElse p.1.head p.2 (wayCopies rest normal)] = b
    have he : edgeOf p.1.head = none := by rcases p.1 with ⟨_ | _⟩ | _ | _ <;> rfl
    rw [eraseEdges_if he]
    simp [eraseCopy, hr, hp, Stmt.beqList_refl]

/-- A block's elaboration is that of its first statement, then that of the rest. -/
theorem elabBlockLive_cons (ctx : Ctx) (s : Stmt) (b : List Stmt) (after : List Place) :
    ∃ ctx₁ ctx₂ A, (elabBlockLive ctx (s :: b) after).2 =
      (if bareDecl s then [s] else elabStmt ctx₁ s A) ++ (elabBlockLive ctx₂ b after).2 := by
  simp only [elabBlockLive, elabStmtLive_snd]
  exact ⟨_, _, _, rfl⟩

/-- A branch that stands for a way out leaves nothing once elaborated. -/
theorem eraseEdges_edge (ctx : Ctx) (k : Bool) (A : List Place) :
    eraseEdges (elabStmt ctx (edge k) A) = [] := by
  have hk : edgeOf (.temp (if k then "$afterRaise" else "$beforeRaise") (.bool false)) = some k := by
    cases k <;> rfl
  have hg : guardedHead (.temp (if k then "$afterRaise" else "$beforeRaise") (.bool false)) = false := by
    cases k <;> rfl
  simp only [edge, elabStmt, elabStmtLive, elabIfWith]
  rw [ite_eq_right (by cases k <;> exact Bool.false_ne_true), ite_eq_right (by simp [hg])]
  exact eraseEdges_way (by rw [edgeOf_elabExpr, hk]; rfl) _ _

/-- So do several of them before a block. -/
theorem eraseEdges_ways {after : List Place} {b out : List Stmt}
    (h : ∀ ctx, eraseEdges (elabBlockLive ctx b after).2 = out) :
    ∀ (ws : List Stmt), (∀ w ∈ ws, ∃ k, w = edge k) →
      ∀ ctx, eraseEdges (elabBlockLive ctx (ws ++ b) after).2 = out
  | [], _, ctx => h ctx
  | w :: ws, hw, ctx => by
    obtain ⟨k, rfl⟩ := hw w List.mem_cons_self
    obtain ⟨c₁, c₂, A, e⟩ := elabBlockLive_cons ctx (edge k) (ws ++ b) after
    have hd : bareDecl (edge k) = false := rfl
    rw [List.cons_append, e, eraseEdges_append, hd, ite_eq_right (by simp), eraseEdges_edge, List.nil_append]
    exact eraseEdges_ways h ws (fun x hx => hw x (List.mem_cons_of_mem _ hx)) c₂

/-- The branches for the ways out of a statement are such branches alone. -/
theorem edgesOf_ways (prog : Program) (s : Stmt) :
    (∀ w ∈ (edgesOf prog s).1, ∃ k, w = edge k) ∧ ∀ w ∈ (edgesOf prog s).2, ∃ k, w = edge k := by
  unfold edgesOf
  repeat' split
  all_goals simp

/-- A statement with no block has no branch in it. -/
theorem edgeStmt_simple (prog : Program) {s : Stmt} (h : Flat.simple s) : edgeStmt prog s = s := by
  cases s <;> first | contradiction | simp [edgeStmt]

theorem bareDecl_edgeStmt (prog : Program) (s : Stmt) : bareDecl (edgeStmt prog s) = bareDecl s := by
  cases s <;> simp [edgeStmt, bareDecl]

/-- Elaborating a statement with no block makes no branch. -/
theorem eraseEdges_elabSimple (ctx : Ctx) {s : Stmt} (h : Flat.simple s) (after : List Place) :
    eraseEdges (elabStmt ctx s after) = stripStmt s := by
  have one (s : Stmt) (b : List Stmt) : eraseEdges (s :: b) =
      (match s with | .ifElse .. | .whileLoop .. => eraseEdges [s] | s => stripStmt s) ++ eraseEdges b := by
    rw [eraseEdges_cons]
    split
    · rfl
    · rfl
    · rename_i h₁ h₂
      rw [eraseEdges_simple (by cases s <;> first | rfl | exact (h₁ _ _ _ rfl).elim | exact (h₂ _ _ rfl).elim)]
  match s with
  | .ifElse .. | .whileLoop .. => contradiction
  | .ret value =>
    cases value <;> simp [elabStmt, elabStmtLive, one, stripStmt, stripExpr_elabReturn]
  | .pass | .loopExit _ | .drop _ | .dropIfPresent _ =>
    simp [elabStmt, elabStmtLive, one, stripStmt]
  | .decl x t init =>
    cases init <;> simp [elabStmt, elabStmtLive, one, stripStmt, stripExpr_elabExpr]
  | .assign p e =>
    simp only [elabStmt, elabStmtLive, elabAssign, elabAssignWith]
    split <;> simp [one, stripStmt, stripExpr_beforeStore, stripExpr_buildInPlace,
      stripExpr_ite_clearEarly, stripExpr_elabExpr, stripPlace_elabPlace]
  | .refDecl .. | .expr _ | .discard _ =>
    simp [elabStmt, elabStmtLive, one, stripStmt, stripExpr_elabExpr]
  | .print _ =>
    simp [elabStmt, elabStmtLive, elabPrintArgs, one, stripStmt, stripExprs_elabPrintOps]

mutual
/-- Elaborating a statement with the ways out in it only inserts drops. -/
theorem eraseEdges_elabStmt (ctx : Ctx) (prog : Program) (s : Stmt) (after : List Place)
    (h : edgedStmt s = false) : eraseEdges (elabStmt ctx (edgeStmt prog s) after) = stripStmt s := by
  match s with
  | .ifElse c a b =>
    simp only [edgedStmt, Bool.or_eq_false_iff, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h
    obtain ⟨⟨hc, ha⟩, hb⟩ := h
    have own (ws vs : List Stmt) (hw : ∀ w ∈ ws, ∃ k, w = edge k) (hv : ∀ w ∈ vs, ∃ k, w = edge k) :
        (∀ ctx after, eraseEdges (elabBlockLive ctx (ws ++ edgeBlock prog a) after).2 = stripBlock a) ∧
        ∀ ctx after, eraseEdges (elabBlockLive ctx (vs ++ edgeBlock prog b) after).2 = stripBlock b :=
      ⟨fun ctx after => eraseEdges_ways (fun ctx => eraseEdges_elabBlock ctx prog a after ha) ws hw ctx,
        fun ctx after => eraseEdges_ways (fun ctx => eraseEdges_elabBlock ctx prog b after hb) vs hv ctx⟩
    simp only [edgeStmt]
    generalize hvs : (if (c == .call "$leaving" []) = true then _ else _ : List Stmt) = vs
    generalize hws : (if (_ : Bool) = true then _ else _ : List Stmt) = ws
    obtain ⟨oa, ob⟩ := own ws vs (by subst hws; split <;> simp) (by subst hvs; split <;> (try split) <;> simp)
    simp only [elabStmt, elabStmtLive, elabIfWith]
    split
    · have copies {ways exits live after} : eraseEdges (elabCleanup ctx ways exits live
          (elabBlockLive { ctx with sl := ctx.sl.noArm c } (vs ++ edgeBlock prog b) after)
          (elabBlockLive { ctx with sl := ctx.sl.noArm c } (vs ++ edgeBlock prog b))) = stripBlock b := by
        refine eraseEdges_wayCopies _ (by simp [ob]) ?_
        intro p hp
        obtain ⟨w, _, rfl⟩ := List.mem_map.mp hp
        rcases w with _ | _ | _ | _ <;> simp [atWay, ob]
      rw [eraseEdges_if (by rw [edgeOf_elabExpr, hc])]
      simp [stripStmt, wayOf_elabExpr, copies, oa, stripExpr_elabExpr, eraseEdges_map_spareFor]
    · split <;> rename_i hg
      · rw [eraseEdges_cons, eraseEdges_if (by rw [edgeOf_elabExpr, hc])]
        simp [stripStmt, wayOf_elabExpr, oa, ob, stripExpr_elabExpr]
      · rw [eraseEdges_if (by rw [edgeOf_elabExpr, hc])]
        simp [firstArm, hg, stripStmt, wayOf_elabExpr, oa, ob, stripExpr_elabExpr]
  | .whileLoop c body =>
    simp only [edgedStmt] at h
    simp only [edgeStmt]
    generalize hws : (if (_ : Bool) = true then _ else _ : List Stmt) = ws
    have ob := fun ctx after => eraseEdges_ways (after := after)
      (fun ctx => eraseEdges_elabBlock ctx prog body after h) ws (by subst hws; split <;> simp) ctx
    simp only [elabStmt, elabStmtLive, elabLoopWith]
    rw [eraseEdges_cons, eraseEdges_while]
    simp [stripStmt, ob, stripExpr_elabExpr]
  | .ret _ | .pass | .loopExit _ | .drop _ | .dropIfPresent _ | .decl .. | .assign .. | .refDecl ..
  | .expr _ | .discard _ | .print _ =>
    rw [edgeStmt_simple prog rfl]
    exact eraseEdges_elabSimple ctx rfl after

/-- So does elaborating a block with them. -/
theorem eraseEdges_elabBlock (ctx : Ctx) (prog : Program) (b : List Stmt) (after : List Place)
    (h : edgedBlock b = false) :
    eraseEdges (elabBlockLive ctx (edgeBlock prog b) after).2 = stripBlock b := by
  match b with
  | [] => simp [edgeBlock, elabBlockLive, stripBlock]
  | s :: rest =>
    simp only [edgedBlock, Bool.or_eq_false_iff] at h
    simp only [edgeBlock]
    refine eraseEdges_ways (fun ctx => ?_) _ (edgesOf_ways prog s).1 ctx
    obtain ⟨c₁, c₂, A, e⟩ := elabBlockLive_cons ctx (edgeStmt prog s)
      ((edgesOf prog s).2 ++ edgeBlock prog rest) after
    rw [e, eraseEdges_append, stripBlock, bareDecl_edgeStmt,
      eraseEdges_ways (fun ctx => eraseEdges_elabBlock ctx prog rest after h.2) _ (edgesOf_ways prog s).2 c₂]
    congr 1
    split
    · rename_i hd
      have hs : Flat.simple s := by cases s <;> first | rfl | simp [bareDecl] at hd
      rw [edgeStmt_simple prog hs, eraseEdges_simple hs]
    · exact eraseEdges_elabStmt c₁ prog s A h.1
end

/-- Reordering the drops after a statement leaves drops. -/
theorem stripBlock_storedLast (s : Stmt) (l : List Stmt) (h : ∀ s ∈ l, isDrop s = true) :
    stripBlock (storedLast s l) = [] := by
  refine stripBlock_of_drops _ fun t ht => h t ?_
  unfold storedLast at ht
  split at ht
  · exact ht
  · simp only [List.mem_append, List.mem_filter] at ht
    rcases ht with ht | ht <;> exact ht.1

mutual
/-- Putting the end of a stored value last changes no source statement. -/
theorem stripStmt_settle (prog : Program) (s : Stmt) : stripStmt (settleStmt prog s) = stripStmt s := by
  match s with
  | .ifElse c a b => simp [settleStmt, stripStmt, stripBlock_settle prog a, stripBlock_settle prog b]
  | .whileLoop c body => simp [settleStmt, stripStmt, stripBlock_settle prog body]
  | .ret _ | .pass | .loopExit _ | .drop _ | .dropIfPresent _ | .decl .. | .assign .. | .refDecl ..
  | .expr _ | .discard _ | .print _ => rfl

/-- The same for a block. -/
theorem stripBlock_settle (prog : Program) (b : List Stmt) :
    stripBlock (settleBlock prog b) = stripBlock b := by
  match b with
  | [] => rfl
  | s :: rest =>
    have ih := stripBlock_settle prog rest
    simp only [settleBlock, stripBlock, stripStmt_settle prog s]
    congr 1
    split
    · have hd : ∀ t ∈ (settleBlock prog rest).takeWhile isDrop, isDrop t = true :=
        fun _ ht => takeWhile_holds _ _ _ ht
      rw [stripBlock_append, stripBlock_storedLast _ _ hd, List.nil_append, ← ih]
      conv => rhs; rw [← List.takeWhile_append_dropWhile (p := isDrop) (l := settleBlock prog rest)]
      rw [stripBlock_append, stripBlock_of_drops _ hd, List.nil_append]
    · exact ih
end

/-- Elaborating a function body with the ways out in it only inserts drops. -/
theorem stripBlock_withEdges (prog p : Program) (sl : Slots) (env : TyEnv) (params : List Place)
    (body : List Stmt) (entry : List Place) :
    stripBlock (withEdges prog (fun b => elabBody p sl env params b entry) body) = stripBlock body := by
  unfold withEdges
  split
  · exact stripBlock_elabBody ..
  · rename_i h
    rw [stripBlock_settle]
    show eraseEdges _ = _
    simp [elabBody_live, eraseEdges_elabBlock _ prog body _ (by simpa using h)]

end MojoGrimoire.Elab
