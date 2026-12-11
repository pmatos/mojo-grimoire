import MojoGrimoire.Elab.Elaborate
import MojoGrimoire.Elab.ElaborateCongr

/-!
Elaboration from summaries gives the same statements as elaboration that
computes the slots live before each loop with `liveStmt`. The summaries
find the same slots, perhaps in another order (`treeStmt_mem`), and
elaboration depends only on which slots are live
(`MojoGrimoire.Elab.ElaborateCongr`). So `elabBody`, which reads the
summaries and walks no loop body once for each loop around it (#811), gives
the body that `elabBlockLive` gives (`elabBody_live`).
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

/-- A loop and the drops after it depend on the members of the sets of slots they drop. -/
theorem loop_out_congr {c : Expr} {D D' E E' : List Place} {Y : List Stmt} (o : List Place)
    (f g : Place → Bool) (h1 : SameMembers D D') (h2 : SameMembers E E') :
    Stmt.whileLoop c (drops o D f ++ Y) :: drops o E g = Stmt.whileLoop c (drops o D' f ++ Y) :: drops o E' g := by
  rw [drops_congr o h1, drops_congr o h2]

/-- Closes a goal that two lists built alike from lists with the same members have the same
members. -/
macro "same_members" : tactic => `(tactic| repeat (with_reducible first
  | assumption
  | exact SameMembers.refl _
  | apply SameMembers.union
  | apply SameMembers.diff
  | apply SameMembers.append
  | apply SameMembers.heldBy
  | apply SameMembers.filter))

/-- *Theorem: a block finds what it assigns in one pass.* What `elabBlockTree` gives, when
asked, as what its block assigns on every path is `mustWriteBlock` (`mustStep_eq`). -/
theorem elabBlockTree_must (ctx : Ctx) (b : List Stmt) (ts : List LiveTree) (after : List Place) :
    (elabBlockTree ctx b ts after).2.2.get = mustWriteBlock ctx.sl b ctx.mustWrite := by
  match b with
  | [] => simp only [elabBlockTree, mustWriteBlock]; rfl
  | s :: rest =>
    have step := mustStep_eq ctx.prog ctx.sl ctx.env s rest ctx.mustWrite
    simp only [elabBlockTree]
    rcases hs : scopeAfter ctx.prog ctx.sl ctx.env s with ⟨sl', env'⟩
    rw [hs] at step
    have ih := elabBlockTree_must { ctx with sl := sl', env := env' } rest ts.tail after
    show mustStep ctx.sl s rest (elabBlockTree { ctx with sl := sl', env := env' } rest ts.tail after).2.2.get
      ctx.mustWrite = _
    rw [ih]
    exact step
termination_by structural b

mutual
/-- *Theorem: elaboration from summaries gives the same statements.* Elaborating a statement
with the slots live before each loop read from its summary gives, when it holds no `break` or
`continue`, the statements that `elabStmtLive` gives, given lists of the slots live after it with the same members, and finds
live before it the same slots. -/
theorem elabStmtTree_live (ctx : Ctx) (s : Stmt) (hs : Stmt.anyExit s = false) {A A' : List Place}
    (h : SameMembers A A') :
    SameMembers (elabStmtTree ctx s (treeStmt ctx.prog ctx.sl ctx.env s) A).1 (elabStmtLive ctx s A').1 ∧
      (elabStmtTree ctx s (treeStmt ctx.prog ctx.sl ctx.env s) A).2 = (elabStmtLive ctx s A').2 := by
  match s with
  | .ifElse c a b =>
    simp only [Stmt.anyExit, Bool.or_eq_false_iff] at hs
    obtain ⟨hy, hy2⟩ := elabBlockTree_live ctx a hs.1 h
    obtain ⟨hn, hn2⟩ := elabBlockTree_live ctx b hs.2 h
    have hb := SameMembers.union hy hn
    simp only [elabStmtTree, elabStmtLive, treeStmt, LiveTree.kids]
    rw [hy2, hn2, elabExpr_congr ctx true c hb]
    refine ⟨?_, ?_⟩
    · same_members
    · congr 3 <;> apply drops_congr <;> same_members
  | .whileLoop c body =>
    have he : SameMembers ((treeStmt ctx.prog ctx.sl ctx.env (.whileLoop c body)).sum.toList A)
        (liveStmt ctx.prog ctx.sl ctx.env (.whileLoop c body) A') := fun d => by
      rw [LiveSum.contains_toList, ← treeStmt_mem _ _ _ _ hs]; exact liveStmt_congr _ _ _ _ hs h d
    simp only [Stmt.anyExit] at hs
    obtain ⟨hl, hl2⟩ := elabBlockTree_live ctx body hs (SameMembers.diff he (SameMembers.refl (tempsIn c)))
    simp only [treeStmt, LiveTree.sum, Thunk.get] at he hl hl2
    simp only [elabStmtTree, elabStmtLive, treeStmt, LiveTree.sum, Thunk.get, LiveTree.kids,
      Slots.atLoop_quiet _ (blockOwnExits_of_anyExit body hs)]
    rw [hl2, elabExpr_congr ctx false c (SameMembers.union (SameMembers.refl _) (SameMembers.union hl h))]
    exact ⟨he, loop_out_congr _ _ _ (by same_members) (by same_members)⟩
  | .loopExit _ => simp [Stmt.anyExit] at hs
  | .ret _ | .pass | .drop _ | .dropIfPresent _ =>
    simp only [elabStmtTree, elabStmtLive]
    exact ⟨liveStmt_congr _ _ _ _ hs h, trivial⟩
  | .decl x t init =>
    simp only [elabStmtTree, elabStmtLive]
    cases init <;> simp only [Option.map_none, Option.map_some] <;> (try rw [elabExpr_congr ctx _ _ h]) <;>
      rw [dying_congr _ _ _ h, retained_congr _ _ h] <;> exact ⟨liveStmt_congr _ _ _ _ hs h, by first | trivial | rfl⟩
  | .refDecl x e =>
    simp only [elabStmtTree, elabStmtLive]
    rw [elabExpr_congr ctx true e h, dying_congr _ _ _ h, retained_congr _ _ h]
    exact ⟨liveStmt_congr _ _ _ _ hs h, rfl⟩
  | .assign p e =>
    simp only [elabStmtTree, elabStmtLive]
    rw [elabAssign_congr ctx p e h]
    exact ⟨liveStmt_congr _ _ _ _ hs h, rfl⟩
  | .expr e =>
    simp only [elabStmtTree, elabStmtLive]
    rw [elabExpr_congr ctx true e h, dying_congr _ _ _ h, retained_congr _ _ h]
    exact ⟨liveStmt_congr _ _ _ _ hs h, rfl⟩
  | .discard e =>
    simp only [elabStmtTree, elabStmtLive]
    rw [elabExpr_congr ctx false e h, dying_congr _ _ _ h, retained_congr _ _ h]
    exact ⟨liveStmt_congr _ _ _ _ hs h, rfl⟩
  | .print args =>
    simp only [elabStmtTree, elabStmtLive]
    rw [elabPrintArgs_congr ctx args h, dying_congr _ _ _ h, retained_congr _ _ h]
    exact ⟨liveStmt_congr _ _ _ _ hs h, rfl⟩
termination_by structural s

/-- Elaborating a block without a `break` or a `continue` from its summaries gives the
statements that `elabBlockLive` gives. -/
theorem elabBlockTree_live (ctx : Ctx) (b : List Stmt) (hb : blockAnyExit b = false) {A A' : List Place}
    (h : SameMembers A A') :
    SameMembers (elabBlockTree ctx b (treeBlock ctx.prog ctx.sl ctx.env b) A).1 (elabBlockLive ctx b A').1 ∧
      (elabBlockTree ctx b (treeBlock ctx.prog ctx.sl ctx.env b) A).2.1 = (elabBlockLive ctx b A').2 := by
  match b with
  | [] => simp only [elabBlockTree, elabBlockLive]; exact ⟨h, trivial⟩
  | s :: rest =>
    simp only [blockAnyExit, Bool.or_eq_false_iff] at hb
    simp only [elabBlockTree, elabBlockLive, treeBlock]
    rcases hs : scopeAfter ctx.prog ctx.sl ctx.env s with ⟨sl', env'⟩
    simp only [List.tail_cons, List.headD_cons]
    obtain ⟨ht, ht2⟩ := elabBlockTree_live { ctx with sl := sl', env := env' } rest hb.2 h
    rw [elabBlockTree_must]
    obtain ⟨hs1, hs2⟩ := elabStmtTree_live { ctx with mustWrite := mustWriteBlock sl' rest ctx.mustWrite } s hb.1 ht
    exact ⟨hs1, by rw [hs2, ht2]⟩
termination_by structural b
end

/-- A body elaborated from its summaries is the body that `elabBlockLive` elaborates, the
elaboration that walks each loop's body to find the slots live before it. -/
theorem elabBody_live (prog : Program) (sl : Slots) (env : TyEnv) (params : List Place)
    (body : List Stmt) (entry : List Place) :
    elabBody prog sl env params body entry =
      let declared := union params (declaredBlock body).reverse
      let owned := declared.flatMap fun p => p :: sl.partsIn p
      let orphans := sl.parts.filter fun q =>
        !(declared.any fun p => (splitPlace p).1 == (splitPlace q).1)
      let owned := orphans ++ owned
      let paramsAndParts := orphans ++ params.flatMap fun p => p :: sl.partsIn p
      let block := elabBlockLive ⟨prog, sl, owned, env, paramsAndParts, false, []⟩ body sl.kept
      drops owned (diff (params ++ entry) block.1) ++ block.2 := by
  simp only [elabBody]
  split
  · rfl
  · next hb =>
    have h := fun ctx => elabBlockTree_live (A := sl.kept) (A' := sl.kept) ctx body (by simpa using hb)
      (SameMembers.refl _)
    rw [SameMembers.diff_right _ (h _).1, (h _).2]

end MojoGrimoire.Elab
