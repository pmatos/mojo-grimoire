import MojoGrimoire.Check.Block
import MojoGrimoire.Elab.Assign
import MojoGrimoire.Elab.Arms
import MojoGrimoire.Elab.LiveHeld
import MojoGrimoire.Elab.LiveTreeInputs
import MojoGrimoire.Elab.MustWrite
import MojoGrimoire.Elab.Quick.Statement

/-!
The elaboration of statements and blocks: what dies at each statement, on
the way into its blocks and after it, given the slots live after it.
`elabStmtLive` and `elabBlockLive` find the slots live before each loop and
what the rest of a block assigns again at each statement. `elabStmtTree` and
`elabBlockTree` read the slots live before a loop from the summaries of its
liveness (`MojoGrimoire.Elab.LiveTree`, #811), and find what the rest of a
block assigns in one pass from its end (`mustStep`, #959). Both give the same
statements (`MojoGrimoire.Elab.ElaborateTree`).
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

mutual
/-- Elaborates the statement `s`, given the slots live after it, and gives
the slots live before it (`liveStmt`) with the elaborated statements. An
`if` takes the slots live before it from its elaborated branches, and a
loop computes them once, for its body and for the block around it, so
neither walks its blocks again to find them (#304). What dies at it, given
what its expressions destroy or consume, dies right after it. The value an
assignment replaces is not live after its expression; a discarded value
dies after what its operation last uses (#191, #250), the value of the
typed discard `_: T = e` too, which declares no slot (#401). When the
operation returns a reference, what that may point into dies after the rest,
but at an expression statement, which reads no reference, all die in one
order (#1594). -/
def elabStmtLive (ctx : Ctx) (s : Stmt) (after : List Place) : List Place × List Stmt :=
  let sl := ctx.sl
  let here (out : List Stmt) : List Place × List Stmt := (liveStmt ctx.prog sl ctx.env s after, out)
  let rest (s' : Stmt) (inner : List Place) (kept : List Place := []) : List Place × List Stmt :=
    here (s' :: dropsAfter ctx [kept] (diff (dying sl s inner after) (retained sl ctx.mustWrite after s))
      (partlyMoved ctx s).contains)
  match s with
  | .ifElse c a b =>
    elabIfWith ctx c (armsRun c) (waysOf ctx.prog c a) after
      (fun exits => liveBlock ctx.prog (sl.yesArm c exits) ctx.env a)
      (liveBlock ctx.prog (sl.noArm c) ctx.env b)
      (fun exits cont => elabBlockLive { ctx with sl := sl.yesArm c exits } a cont)
      (fun cont => elabBlockLive { ctx with sl := sl.noArm c } b cont)
  | .whileLoop c body =>
    elabLoopWith ctx c (liveStmt ctx.prog sl ctx.env (.whileLoop c body) after) after
      (fun loopCtx head => elabBlockLive loopCtx body head)
  | .ret value => here [.ret (value.map (elabReturn ctx))]
  | .loopExit k => here [.loopExit k]
  | .pass => here [.pass]
  | .drop p => here [.drop p]
  | .dropIfPresent p => here [.dropIfPresent p]
  | .decl x t init =>
    let init' := init.map fun e => elabExpr (ctx.valueOf e) (x != "_" || returnsRef ctx.prog ctx.env e) e after
    rest (.decl x t (init'.map (·.out)))
      ((init'.map (·.dropped)).getD [] ++ (init.map (consumedIn ctx)).getD [])
      (if x == "_" || isPointer t then [] else (init.map (keptSlots ctx)).getD [])
  | .refDecl x e =>
    let e' := elabExpr ctx.bound true e after
    rest (.refDecl x e'.out) (e'.dropped ++ consumedIn ctx e)
  | .assign p e => here (elabAssign ctx p e after)
  | .expr e =>
    let e' := elabExpr ctx (!returnsRef ctx.prog ctx.env e) e after
    rest (.expr e'.out) (e'.dropped ++ consumedIn ctx e)
  | .discard e =>
    -- What the pointers in the value point to outlives its destructor (#1822).
    let e' := elabExpr ctx (returnsRef ctx.prog ctx.env e || !(pointedBy ctx.prog ctx.sl ctx.env e).isEmpty) e after
    rest (.discard e'.out) (e'.dropped ++ consumedIn ctx e)
  | .print args =>
    let args' := elabPrintArgs ctx args after
    rest (.print args') (droppedList args' ++ consumedList ctx args)

/-- Whether the statement is a declaration without an initializer, which
elaborates to itself: its value is filled in later. -/
def bareDecl : Stmt → Bool
  | .decl _ _ none => true
  | _ => false

/-- The slots live on entry and the elaborated block. -/
def elabBlockLive (ctx : Ctx) (b : List Stmt) (after : List Place) : List Place × List Stmt :=
  match b with
  | [] => (after, [])
  | s :: rest =>
    let (sl, env) := scopeAfter ctx.prog ctx.sl ctx.env s
    let tail := elabBlockLive { ctx with sl, env, owned := ctx.ownedAfter s } rest after
    let must := mustWriteBlock sl rest ctx.mustWrite
    let here := elabStmtLive { ctx with mustWrite := must } s tail.1
    (here.1, (if bareDecl s then [s] else here.2) ++ tail.2)
end

mutual
/-- Elaborates the statement `s` as `elabStmtLive` does, given the summaries
`t` of its liveness (`treeStmt`): a loop reads the slots live before it from
its summary instead of walking its body again, so no loop body is walked
once for each loop around it (#811). A statement without a block is
elaborated by `elabStmtLive`. -/
def elabStmtTree (ctx : Ctx) (s : Stmt) (t : LiveTree) (after : List Place) : List Place × List Stmt :=
  match s with
  | .ifElse c a b =>
    elabIfWith ctx c (armsRun c) (waysOf ctx.prog c a) after
      (fun exits => (blockSum t.kids.1 (exitSummaries (ctx.sl.yesArm c exits))).toList)
      (blockSum t.kids.2 (exitSummaries (ctx.sl.noArm c))).toList
      (fun exits cont =>
        let r := elabBlockTree { ctx with sl := ctx.sl.yesArm c exits } a t.kids.1 cont; (r.1, r.2.1))
      (fun cont => let r := elabBlockTree { ctx with sl := ctx.sl.noArm c } b t.kids.2 cont; (r.1, r.2.1))
  | .whileLoop c body =>
    elabLoopWith ctx c ((t.apply (exitSummaries ctx.sl)).toList after) after
      (fun loopCtx head => let r := elabBlockTree loopCtx body t.kids.1 head; (r.1, r.2.1))
  | s => elabStmtLive ctx s after

/-- Elaborates the block `b` as `elabBlockLive` does, given the summaries
`ts` of its statements (`treeBlock`), and gives, when asked, what `b`
assigns on every path (`mustWriteBlock`). Each statement reads what the
rest of the block assigns from the rest's own result, found once from the
end of the block (`mustStep`), not by walking the rest again (#959). -/
def elabBlockTree (ctx : Ctx) (b : List Stmt) (ts : List LiveTree) (after : List Place) :
    List Place × List Stmt × Thunk (List Place) :=
  match b with
  | [] => (after, [], Thunk.pure ctx.mustWrite)
  | s :: rest =>
    let (sl, env) := scopeAfter ctx.prog ctx.sl ctx.env s
    let tail := elabBlockTree { ctx with sl, env, owned := ctx.ownedAfter s } rest ts.tail after
    let must := tail.2.2.get
    let here := elabStmtTree { ctx with mustWrite := must } s (ts.headD (.step .next LiveSum.id)) tail.1
    (here.1, (if bareDecl s then [s] else here.2) ++ tail.2.1,
      Thunk.mk fun _ => mustStep ctx.sl s rest must ctx.mustWrite)
end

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
    have ih := elabBlockTree_must { ctx with sl := sl', env := env', owned := ctx.ownedAfter s } rest ts.tail after
    show mustStep ctx.sl s rest (elabBlockTree { ctx with sl := sl', env := env', owned := ctx.ownedAfter s } rest ts.tail after).2.2.get
      ctx.mustWrite = _
    rw [ih]
    exact step
termination_by structural b

/-- Elaborates the statement `s` given the slots live after it. -/
def elabStmt (ctx : Ctx) (s : Stmt) (after : List Place) : List Stmt :=
  (elabStmtLive ctx s after).2

/-- The statements that `elabStmtLive` gives are `elabStmt`'s. -/
theorem elabStmtLive_snd (ctx : Ctx) (s : Stmt) (after : List Place) :
    (elabStmtLive ctx s after).2 = elabStmt ctx s after := rfl

/-- Elaborates the block `b` given the slots live after it. -/
def elabBlock (ctx : Ctx) (b : List Stmt) (after : List Place) : List Stmt :=
  (elabBlockLive ctx b after).2

end MojoGrimoire.Elab
