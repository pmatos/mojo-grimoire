import MojoGrimoire.Elab.ElaborateTree

/-!
The elaboration of a body from the summaries of its liveness as it was
before #959, which finds what the rest of a block assigns on every path by
walking the rest again at each statement (`mustWriteBlock`), and the
theorem that `elabBody`, which finds it in one pass from the end of each
block (`mustStep`), gives the same statements. The definitions are
`elabStmtTree`, `elabBlockTree` and `elabBody` before #959, word for word
but their names, extended with the protected branches of #974, the ways out
of a loop of #990 and the copies of a cleanup of #1460.
-/

namespace MojoGrimoireTest.Elab.BodyMust

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab

mutual
/-- Elaborates the statement `s` as `elabStmtLive` does, given the summaries
`t` of its liveness (`treeStmt`): a loop reads the slots live before it from
its summary instead of walking its body again, so no loop body is walked
once for each loop around it (#811). A statement without a block is
elaborated by `elabStmtLive`. -/
def elabStmtTreeWalk (ctx : Ctx) (s : Stmt) (t : LiveTree) (after : List Place) : List Place × List Stmt :=
  let sl := ctx.sl
  match s with
  | .ifElse c a b =>
    elabIfWith ctx c (armsRun c) (waysOf ctx.prog c a) after
      (fun exits => (blockSum t.kids.1 (exitSummaries (sl.yesArm c exits))).toList)
      (blockSum t.kids.2 (exitSummaries (sl.noArm c))).toList
      (fun exits cont => elabBlockTreeWalk { ctx with sl := sl.yesArm c exits } a t.kids.1 cont)
      (fun cont => elabBlockTreeWalk { ctx with sl := sl.noArm c } b t.kids.2 cont)
  | .whileLoop c body =>
    elabLoopWith ctx c ((t.apply (exitSummaries sl)).toList after) after
      (fun loopCtx head => elabBlockTreeWalk loopCtx body t.kids.1 head)
  | s => elabStmtLive ctx s after

/-- Elaborates the block `b` as `elabBlockLive` does, given the summaries
`ts` of its statements (`treeBlock`). -/
def elabBlockTreeWalk (ctx : Ctx) (b : List Stmt) (ts : List LiveTree) (after : List Place) :
    List Place × List Stmt :=
  match b with
  | [] => (after, [])
  | s :: rest =>
    let (sl, env) := scopeAfter ctx.prog ctx.sl ctx.env s
    let tail := elabBlockTreeWalk { ctx with sl, env, owned := ctx.ownedAfter s } rest ts.tail after
    let must := mustWriteBlock sl rest ctx.mustWrite
    let here := elabStmtTreeWalk { ctx with mustWrite := must } s (ts.headD (.step .next LiveSum.id)) tail.1
    (here.1, (if bareDecl s then [s] else here.2) ++ tail.2)
end

/-- Elaborates a function body. `params` are the slots the function owns on
entry, in the order they die; those the body never uses before it defines
them are dropped before it runs. Each owned slot is followed by its
assigned parts, and a part of a parameter the function does not own, such
as `self` in an initializer, is owned for its own destruction alone and
dies first. Those parts and the assigned parts of the parameters die with
the parameters, before a call's temporaries (#453). The slots the caller
reads (`Slots.kept`) are live once it ends; the locals die after them,
the last declared first. The assigned
parts `entry` of the parameters that hold a value on entry die before the
body runs when it replaces them before any use (#396). The block is
elaborated from the summaries of its liveness (`elabBlockTreeWalk`). -/
def elabBodyWalk (prog : Program) (sl : Slots) (env : TyEnv) (params : List Place)
    (body : List Stmt) (entry : List Place := []) : List Stmt :=
  let declared := union params (declaredBlock body).reverse
  let owned := declared.flatMap fun p => p :: sl.partsIn p
  let orphans := sl.parts.filter fun q =>
    !(declared.any fun p => (splitPlace p).1 == (splitPlace q).1)
  let owned := sl.result ++ orphans ++ owned
  let paramsAndParts := orphans ++ params.flatMap fun p => p :: sl.partsIn p
  let ctx : Ctx := ⟨prog, sl, owned, env, paramsAndParts, false, [], false, declaredAgain body, false⟩
  let block := elabBlockTreeWalk ctx body (treeBlock prog sl env body) sl.kept
  drops owned (diff (params ++ entry) block.1) ++ block.2

mutual
/-- The elaboration of a statement before #959 gives what `elabStmtTree` gives. -/
theorem elabStmtTreeWalk_eq (ctx : Ctx) (s : Stmt) (t : LiveTree) (A : List Place) :
    elabStmtTreeWalk ctx s t A = elabStmtTree ctx s t A := by
  match s with
  | .ifElse c a b =>
    simp only [elabStmtTreeWalk, elabStmtTree, elabBlockTreeWalk_eq _ a, elabBlockTreeWalk_eq _ b]
  | .whileLoop c body => simp only [elabStmtTreeWalk, elabStmtTree, elabBlockTreeWalk_eq _ body]
  | .loopExit _ | .ret _ | .pass | .drop _ | .dropIfPresent _ | .decl .. | .refDecl .. | .assign ..
  | .expr _ | .discard _ | .print _ => simp only [elabStmtTreeWalk, elabStmtTree]
termination_by structural s

/-- The elaboration of a block before #959 gives what `elabBlockTree` gives. -/
theorem elabBlockTreeWalk_eq (ctx : Ctx) (b : List Stmt) (ts : List LiveTree) (A : List Place) :
    elabBlockTreeWalk ctx b ts A = ((elabBlockTree ctx b ts A).1, (elabBlockTree ctx b ts A).2.1) := by
  match b with
  | [] => simp only [elabBlockTreeWalk, elabBlockTree]
  | s :: rest =>
    simp only [elabBlockTreeWalk, elabBlockTree, elabBlockTreeWalk_eq _ rest, elabStmtTreeWalk_eq _ s,
      elabBlockTree_must]
termination_by structural b
end

/-- `elabBody` gives the statements that it gave before #959. -/
theorem elabBody_eq_walk (prog : Program) (sl : Slots) (env : TyEnv) (params : List Place)
    (body : List Stmt) (entry : List Place) :
    elabBody prog sl env params body entry = elabBodyWalk prog sl env params body entry := by
  simp only [elabBody, elabBodyWalk, elabBlockTreeWalk_eq]

end MojoGrimoireTest.Elab.BodyMust
