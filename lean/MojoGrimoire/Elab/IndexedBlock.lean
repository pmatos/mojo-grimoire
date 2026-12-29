import MojoGrimoire.Elab.BlockPreparation
import MojoGrimoire.Elab.BlockPass
import MojoGrimoire.Elab.BlockNames
import MojoGrimoire.Elab.BlockEdges

/-!
Thread the ownership index forward and the live layers backward through
a block. Only a possible change in destruction order requires rebuilding
the index. Each recursive block gives the exact ordered live list at its
boundary, so tests, exits and ordinary steps can use the existing rules.
The count concerns the indexed work, including materialization. It does
not measure scope lookup, summaries, ordinary expression evaluation or
the internals of steps that use the full rule.
-/

namespace MojoGrimoire.Elab.BlockPlan

open MojoGrimoire.Core MojoGrimoire.Check LiveLayers

/-- At the boundary, read the live list in order. -/
def realize (r : Counted (Live × List Stmt)) : Counted (List Place × List Stmt) :=
  let full := r.value.1.read
  ⟨(full.value, r.value.2), r.work + full.work⟩

theorem Agrees.realize_eq {r : Counted (Live × List Stmt)} {p : List Place × List Stmt}
    (h : Agrees r p) : (realize r).value = p := Prod.ext h.1.read_eq h.2

def save (pair : Counted (List Place × List Stmt)) (work : Nat) : Counted (Live × List Stmt) :=
  let r := pack pair.value
  ⟨r.value, work + pair.work + r.work⟩

theorem save_eq (pair : Counted (List Place × List Stmt)) (work : Nat)
    (out : List Place × List Stmt) (h : pair.value = out) : Agrees (save pair work) out := by
  subst out
  exact pack_eq _

/-- Keep the full rule where held parts affect the ordered input. -/
def flat (ctx : Ctx) (i : OwnedIndex) (l : Live) (s : Stmt) : Counted (Live × List Stmt) :=
  if ctx.sl.parts.isEmpty then straight ctx i l s else
    let full := l.read
    save ⟨emitted s (elabStmtLive ctx s full.value), i.size⟩ full.work

theorem flat_eq {ctx : Ctx} {i : OwnedIndex} {l : Live} {ps : List Place}
    (hi : i.Correct ctx.owned) (hl : l.Correct ps) (s : Stmt) :
    Agrees (flat ctx i l s) (emitted s (elabStmtLive ctx s ps)) := by
  unfold flat
  split
  · next h => exact straight_eq hi hl (List.isEmpty_iff.mp h) _
  · simp only [hl.read_eq]
    exact pack_eq _

mutual
/-- Each arm inherits the same ownership order and has its own live
continuation. A protected body can supply several ways into a cleanup. -/
def stmt (ctx : Ctx) (i : OwnedIndex) (s : Stmt) (t : LiveTree) (w : LaterWrites.Tree)
    (l : Live) : Counted (Live × List Stmt) :=
  match s with
  | .ifElse c a b =>
    let full := l.read
    let after := full.value
    if (c == .call "$finally" [] || c == .call "$leaving" []) || guardedHead c then
      save ⟨passStmt ctx s t w after, i.size⟩ full.work
    else
      let no := realize (block {ctx with sl := ctx.sl.noArm c} i b t.kids.2 w.no after)
      let exits := ctx.sl.armExits c (blockSum t.kids.2 (exitSummaries (ctx.sl.noArm c))).toList after
      let yes := realize (block {ctx with sl := ctx.sl.yesArm c exits} i a t.kids.1 w.yes
        (blockEnd c no.value.1 after))
      save (branch ctx i c yes.value no.value) (full.work + yes.work + no.work)
  | .whileLoop c body =>
    let full := l.read
    let after := full.value
    let entry := (t.apply (exitSummaries ctx.sl)).toList after
    let head := diff entry (tempsIn c)
    let inner := realize (block {ctx with sl := ctx.sl.atLoop after head} i body t.kids.1 w.yes head)
    save (loop ctx i c entry after inner.value) (full.work + inner.work)
  | _ => flat ctx i l s

/-- A block takes the ordinary summary trees, including the answers
about writes after each statement. -/
def block (ctx : Ctx) (i : OwnedIndex) (b : List Stmt) (ts : List LiveTree)
    (ws : List LaterWrites.Tree) (after : List Place) : Counted (Live × List Stmt) :=
  match b with
  | [] => pack (after, [])
  | s :: rest =>
    let (sl, env) := scopeAfter ctx.prog ctx.sl ctx.env s
    let slots := next ctx i s
    let tail := block {ctx with sl, env, owned := ctx.ownedAfter s} slots.value rest ts.tail ws.tail after
    let w := ws.headD default
    let here := stmt {ctx with mustWrite := w.known} i s (ts.headD (.step .next LiveSum.id)) w tail.value.1
    ⟨(here.value.1, here.value.2 ++ tail.value.2), slots.work + tail.work + here.work + 1⟩
end

mutual
theorem stmt_eq (ctx : Ctx) (i : OwnedIndex) (hi : i.Correct ctx.owned)
    (s : Stmt) (t : LiveTree) (w : LaterWrites.Tree) {l : Live} {ps : List Place} (hl : l.Correct ps) :
    Agrees (stmt ctx i s t w l) (emitted s (passStmt ctx s t w ps)) := by
  match s with
  | .ifElse c a b =>
    simp only [stmt, hl.read_eq, emitted, bareDecl, Bool.false_eq_true, ite_false]
    split
    · exact pack_eq _
    · next h =>
      have hf := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr h)
      have no := (block_eq {ctx with sl := ctx.sl.noArm c} i hi b t.kids.2 w.no ps).realize_eq
      have yes (exits : Exits) (cont : List Place) :=
        (block_eq {ctx with sl := ctx.sl.yesArm c exits} i hi a t.kids.1 w.yes cont).realize_eq
      apply save_eq
      simp only [no, yes, passStmt]
      exact branch_eq hi c _ _ _ _ (fun exits cont =>
        passBlock {ctx with sl := ctx.sl.yesArm c exits} a t.kids.1 w.yes cont)
        (fun cont => passBlock {ctx with sl := ctx.sl.noArm c} b t.kids.2 w.no cont) hf.1 hf.2
  | .whileLoop c body =>
    have inner (x : Exits) (cont : List Place) :=
      (block_eq {ctx with sl := {ctx.sl with exits := x}} i hi body t.kids.1 w.yes cont).realize_eq
    simp only [stmt, hl.read_eq, emitted, bareDecl, Bool.false_eq_true, ite_false]
    apply save_eq
    simp only [passStmt, Slots.atLoop, inner]
    exact loop_eq hi c _ _ (fun k head => passBlock k body t.kids.1 w.yes head)
  | .pass | .decl .. | .refDecl .. | .assign .. | .expr _ | .discard _ | .print _ | .ret _
  | .drop _ | .dropIfPresent _ | .loopExit _ =>
    simp only [stmt, passStmt]
    exact flat_eq hi hl _
termination_by structural s

/-- Both the statements and every occurrence in the entry list agree. -/
theorem block_eq (ctx : Ctx) (i : OwnedIndex) (hi : i.Correct ctx.owned)
    (b : List Stmt) (ts : List LiveTree) (ws : List LaterWrites.Tree) (after : List Place) :
    Agrees (block ctx i b ts ws after) (passBlock ctx b ts ws after) := by
  match b with
  | [] => exact pack_eq _
  | s :: rest =>
    simp only [block, passBlock]
    rcases hs : scopeAfter ctx.prog ctx.sl ctx.env s with ⟨sl, env⟩
    have tail := block_eq {ctx with sl, env, owned := ctx.ownedAfter s}
      _ (next_correct hi s) rest ts.tail ws.tail after
    have here := stmt_eq {ctx with mustWrite := (ws.headD default).known} i hi s
      (ts.headD (.step .next LiveSum.id)) (ws.headD default) tail.1
    exact ⟨here.1, (congrArg (· ++ _) here.2).trans (congrArg (_ ++ ·) tail.2)⟩
termination_by structural b
end

/-- The measured block traversal, from building the index to reading
the slots on entry. The summary trees are inputs to this count. -/
def prepared (ctx : Ctx) (b : List Stmt) (ts : List LiveTree) (ws : List LaterWrites.Tree)
    (after : List Place) : Counted (List Place × List Stmt) :=
  let i := OwnedIndex.build ctx.owned
  let r := realize (block ctx i.value b ts ws after)
  ⟨r.value, i.work + r.work⟩

theorem prepared_eq (ctx : Ctx) (b : List Stmt) (ts : List LiveTree) (ws : List LaterWrites.Tree)
    (after : List Place) :
    (prepared ctx b ts ws after).value = passBlock ctx b ts ws after :=
  (block_eq ctx _ (OwnedIndex.build_correct _) b ts ws after).realize_eq

/-- A standalone traversal builds its own scope. A whole body shares
the scope already prepared for its liveness summaries. -/
def run (ctx : Ctx) (b : List Stmt) (ts : List LiveTree) (ws : List LaterWrites.Tree)
    (after : List Place) : Counted (List Place × List Stmt) :=
  prepared {ctx with sl := ctx.sl.indexed ctx.env} b ts ws after

theorem run_eq (ctx : Ctx) (b : List Stmt) (ts : List LiveTree) (ws : List LaterWrites.Tree)
    (after : List Place) :
    (run ctx b ts ws after).value = passBlock ctx b ts ws after := by
  simp only [run, Slots.indexed_eq, prepared_eq]

end MojoGrimoire.Elab.BlockPlan
