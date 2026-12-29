import MojoGrimoire.Elab.LaterWrites
import MojoGrimoire.Elab.MustCtx
import MojoGrimoire.Elab.Statements

/-!
The elaboration of a block that reads what the rest of each block assigns on
every path from the trees of `MojoGrimoire.Elab.LaterWrites`, found once for
the whole block and the blocks inside it (#971). `elabBlockTree` finds it with
a list of writes for each suffix, which a binding of a reference may walk
again. Both give the same statements and slots, in the same order, and
`elabBlockTree` is computed so (`elabBlockTree_eq_pass`).
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

/-- The ends of an `if` do not depend on the writes after it. -/
theorem elabIfWith_must (ctx : Ctx) (w : List Place) (c : Expr) (run : Bool × Bool) (ways : List Way)
    (after : List Place) (yesLive : Exits → List Place → List Place) (noLive : List Place → List Place)
    (yesBlock : Exits → List Place → List Place × List Stmt)
    (noBlock : List Place → List Place × List Stmt) :
    elabIfWith { ctx with mustWrite := w } c run ways after yesLive noLive yesBlock noBlock =
      elabIfWith ctx c run ways after yesLive noLive yesBlock noBlock := by
  simp only [elabIfWith, MustCtx.expr w ctx, MustCtx.consumed ctx w]
  rfl

mutual
/-- `elabStmtTree`, given the tree `w` of the writes after the statement. -/
def passStmt (ctx : Ctx) (s : Stmt) (t : LiveTree) (w : LaterWrites.Tree) (after : List Place) :
    List Place × List Stmt :=
  match s with
  | .ifElse c a b =>
    elabIfWith ctx c (armsRun c) (waysOf ctx.prog c a) after
      (fun exits => (blockSum t.kids.1 (exitSummaries (ctx.sl.yesArm c exits))).toList)
      (blockSum t.kids.2 (exitSummaries (ctx.sl.noArm c))).toList
      (fun exits cont => passBlock { ctx with sl := ctx.sl.yesArm c exits } a t.kids.1 w.yes cont)
      (fun cont => passBlock { ctx with sl := ctx.sl.noArm c } b t.kids.2 w.no cont)
  | .whileLoop c body =>
    elabLoopWith ctx c ((t.apply (exitSummaries ctx.sl)).toList after) after
      (fun loopCtx head => passBlock loopCtx body t.kids.1 w.yes head)
  | s => elabStmtLive ctx s after

/-- `elabBlockTree`, given the trees `ws` of the writes after each statement. -/
def passBlock (ctx : Ctx) (b : List Stmt) (ts : List LiveTree) (ws : List LaterWrites.Tree)
    (after : List Place) : List Place × List Stmt :=
  match b with
  | [] => (after, [])
  | s :: rest =>
    let (sl, env) := scopeAfter ctx.prog ctx.sl ctx.env s
    let tail := passBlock { ctx with sl, env, owned := ctx.ownedAfter s } rest ts.tail ws.tail after
    let w := ws.headD default
    let here := passStmt { ctx with mustWrite := w.known } s (ts.headD (.step .next LiveSum.id)) w tail.1
    (here.1, (if bareDecl s then [s] else here.2) ++ tail.2)
end

/-- A simple statement uses information about later writes only through
the proper parts it retains. -/
theorem flatWrites (ctx : Ctx) (s : Stmt) (t : LiveTree) (after w : List Place)
    (hs : Flat.simple s) (h : retained ctx.sl w after s = retained ctx.sl ctx.mustWrite after s) :
    elabStmtTree { ctx with mustWrite := w } s t after = elabStmtTree ctx s t after := by
  cases s with
  | ifElse | whileLoop => contradiction
  | assign p e => simp only [elabStmtTree, elabStmtLive, MustCtx.assign ctx w p e after h]
  | _ =>
    simp only [elabStmtTree, elabStmtLive, h, MustCtx.valueOf w ctx, MustCtx.expr w (ctx.valueOf _),
      MustCtx.bound w ctx, MustCtx.expr w ctx.bound,
      MustCtx.expr w ctx, MustCtx.consumed ctx w,
      MustCtx.list ctx w, MustCtx.ret ctx w, MustCtx.printArgs ctx w, MustCtx.moved ctx w] <;> rfl

theorem Alike.yesArm {sl sl' : Slots} (h : LaterWrites.Alike sl sl') (c : Expr) (x : Exits) :
    LaterWrites.Alike sl (sl'.yesArm c x) := by
  unfold Slots.yesArm
  repeat' split
  all_goals exact ⟨h.parts, h.fieldwise, h.bound⟩

theorem Alike.noArm {sl sl' : Slots} (h : LaterWrites.Alike sl sl') (c : Expr) :
    LaterWrites.Alike sl (sl'.noArm c) := by
  unfold Slots.noArm
  split <;> exact ⟨h.parts, h.fieldwise, h.bound⟩

mutual
/-- The pass gives the statement that `elabStmtTree` gives with all the writes
after it, `w`, when `later` tells the same slots from others. -/
theorem passVisit_eq (ctx : Ctx) (s : Stmt) (t : LiveTree) (after : List Place) {sl : Slots}
    {idx : Option OwnedIndex.Roots} (ok : Flat.Valid idx sl.parts)
    (h : LaterWrites.Alike sl ctx.sl) {later : Place → Counted Bool} {w : List Place}
    (agree : ∀ q, (splitPlace q).2.isEmpty = false → (later q).value = w.contains q) (k : List Place)
    (hk : retained ctx.sl k after s = retained ctx.sl w after s) :
    passStmt { ctx with mustWrite := k } s t
        (.node k (LaterWrites.visit idx sl later s).yes (LaterWrites.visit idx sl later s).no) after =
      elabStmtTree { ctx with mustWrite := w } s t after := by
  match s with
  | .ifElse c a b =>
    have ha (x : Exits) (B : List Place) := passWalk_eq { ctx with sl := ctx.sl.yesArm c x } a t.kids.1 B
      ok (Alike.yesArm h c x) agree k
    have hb (B : List Place) := passWalk_eq { ctx with sl := ctx.sl.noArm c } b t.kids.2 B
      ok (Alike.noArm h c) agree k
    simp only [passStmt, elabStmtTree, LaterWrites.visit, LaterWrites.Tree.yes, LaterWrites.Tree.no]
    rw [elabIfWith_must ctx k, elabIfWith_must ctx w]
    simp only at ha hb
    simp only [ha, hb]
  | .whileLoop c body =>
    have hb (x : Exits) (B : List Place) := passWalk_eq { ctx with sl := { ctx.sl with exits := x } } body
      t.kids.1 B (sl := sl) ok ⟨h.parts, h.fieldwise, h.bound⟩ agree k
    simp only [passStmt, elabStmtTree, LaterWrites.visit, LaterWrites.Tree.yes, elabLoopWith, Slots.atLoop]
    simp only at hb
    simp only [hb, MustCtx.expr k ctx, MustCtx.expr w ctx, MustCtx.consumed ctx k, MustCtx.consumed ctx w]
    rfl
  | .pass | .decl .. | .refDecl .. | .assign .. | .expr _ | .discard _ | .print _ | .ret _
  | .drop _ | .dropIfPresent _ | .loopExit _ =>
    have := flatWrites { ctx with mustWrite := w } _ t after k (by rfl) hk
    simpa only [elabStmtTree, passStmt] using this
termination_by structural s

/-- *Theorem: one pass over a body.* The pass gives the slots and the statements
that `elabBlockTree` gives, in the same order. -/
theorem passWalk_eq (ctx : Ctx) (b : List Stmt) (ts : List LiveTree) (after : List Place) {sl : Slots}
    {idx : Option OwnedIndex.Roots} (ok : Flat.Valid idx sl.parts)
    (h : LaterWrites.Alike sl ctx.sl) {outer : Place → Counted Bool} {w : List Place}
    (agree : ∀ q, (splitPlace q).2.isEmpty = false → (outer q).value = w.contains q) (k : List Place) :
    passBlock { ctx with mustWrite := k } b ts (LaterWrites.walk idx sl outer b).trees after =
      ((elabBlockTree { ctx with mustWrite := w } b ts after).1,
        (elabBlockTree { ctx with mustWrite := w } b ts after).2.1) := by
  match b with
  | [] => simp only [passBlock, elabBlockTree]
  | s :: rest =>
    have hn := h.after ctx.prog ctx.env s
    have must := elabBlockTree_must
    simp only [passBlock, elabBlockTree, LaterWrites.walk, LaterWrites.cons_trees,
      LaterWrites.answers_eq, List.tail_cons, List.headD_cons, LaterWrites.Tree.known]
    rcases hs : scopeAfter ctx.prog ctx.sl ctx.env s with ⟨sl', env'⟩
    rw [hs] at hn
    have next : Flat.Valid idx (LaterWrites.names sl s).parts := by
      rw [LaterWrites.names_parts]
      exact ok
    have ih := passWalk_eq { ctx with sl := sl', env := env', owned := ctx.ownedAfter s } rest ts.tail after
      next hn agree k
    have later := LaterWrites.ask_block next hn agree rest
    have own : ({ ctx with mustWrite := k } : Ctx).ownedAfter s = ctx.ownedAfter s := by cases s <;> rfl
    have own' : ({ ctx with mustWrite := w } : Ctx).ownedAfter s = ctx.ownedAfter s := by cases s <;> rfl
    simp only [own, own', must]
    simp only at ih
    rw [ih]
    rw [passVisit_eq ctx s _ _ ok h later _ (LaterWrites.retained_known ok h s _ later _)]
termination_by structural b
end

/-- The standalone statement uses the direct searches. -/
theorem passStmt_eq (ctx : Ctx) (s : Stmt) (t : LiveTree) (after : List Place) {sl : Slots}
    (h : LaterWrites.Alike sl ctx.sl) {later : Place → Counted Bool} {w : List Place}
    (agree : ∀ q, (splitPlace q).2.isEmpty = false → (later q).value = w.contains q) (k : List Place)
    (hk : retained ctx.sl k after s = retained ctx.sl w after s) :
    passStmt { ctx with mustWrite := k } s t
        (.node k (LaterWrites.stmt sl later s).yes (LaterWrites.stmt sl later s).no) after =
      elabStmtTree { ctx with mustWrite := w } s t after := by
  exact passVisit_eq ctx s t after (idx := none) (by simp [Flat.Valid]) h agree k hk

/-- The index prepared for the body is valid for the entire pass. -/
theorem passBlock_eq (ctx : Ctx) (b : List Stmt) (ts : List LiveTree) (after : List Place) {sl : Slots}
    (h : LaterWrites.Alike sl ctx.sl) {outer : Place → Counted Bool} {w : List Place}
    (agree : ∀ q, (splitPlace q).2.isEmpty = false → (outer q).value = w.contains q) (k : List Place) :
    passBlock { ctx with mustWrite := k } b ts (LaterWrites.block sl outer b).trees after =
      ((elabBlockTree { ctx with mustWrite := w } b ts after).1,
        (elabBlockTree { ctx with mustWrite := w } b ts after).2.1) := by
  exact passWalk_eq ctx b ts after (Flat.prepare_valid sl.parts b) h agree k

/-- `elabBlockTree` by the pass. The trees of the writes after each statement
are found first, once for the whole block. -/
def elabBlockPass (ctx : Ctx) (b : List Stmt) (ts : List LiveTree) (after : List Place) :
    List Place × List Stmt × Thunk (List Place) :=
  let ws := LaterWrites.block ctx.sl (Counted.contains ctx.mustWrite) b
  let r := passBlock ctx b ts ws.trees after
  (r.1, r.2, Thunk.mk fun _ => mustWriteBlockJoin ctx.sl b ctx.mustWrite)

@[csimp] theorem elabBlockTree_eq_pass : elabBlockTree = elabBlockPass := by
  funext ctx b ts after
  have h := passBlock_eq ctx b ts after ⟨rfl, rfl, fun _ => rfl⟩
    (fun q _ => Counted.contains_value ctx.mustWrite q) ctx.mustWrite
  unfold elabBlockPass
  simp only [h]
  refine Prod.ext rfl (Prod.ext rfl (Thunk.ext ?_))
  rw [elabBlockTree_must, mustWriteBlockJoin_eq]
  rfl

end MojoGrimoire.Elab
