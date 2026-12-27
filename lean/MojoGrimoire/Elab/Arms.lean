import MojoGrimoire.Elab.Origins
import MojoGrimoire.Elab.Operations
import MojoGrimoire.Elab.Reached
import MojoGrimoire.Elab.LiveStmt
import MojoGrimoire.Check.Block

/-!
Completing an `if` and a loop from the traversals of their blocks.

A statement with blocks destroys what dies on the way into each block or
after it. For a protected body, that is on the way into its handler or its
cleanup. A cleanup runs on every way out of its body, and what it destroys
depends on where that way goes on to, so the explicit form holds a copy of
it for each way that the body can take (`wayCopies`, #1460).
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

/-- What dies as the way `w` enters its copy of the cleanup of a `finally`:
on an error, what is live at the statement, `live`, and the cleanup and
where the error goes on to do not use; on a `return`, the value it has made
when a cleanup on its way always leaves another way (`Slots.result`).
It may have died in an earlier cleanup already.
Before a `return`, a `break` or a `continue`, every other value has died at
its last use. -/
def atWay (ctx : Ctx) (exits : Exits) (live : List Place) : Way → List Stmt
  | .raised => drops ctx.owned (diff live exits.raised) (fun _ => true)
  | .returned => drops ctx.owned (diff ctx.sl.result exits.returned) (fun _ => true)
  | .exit _ | .around => []

/-- The explicit cleanup of a `finally`: its copy for each of the `ways` out
of the body, elaborated by `noBlock` for the slots live where the way goes
on to, and that of the body's normal end, `normal`, last. `live` holds what
is live at the statement, and `exits` where the ways out go. On the normal
end, what only an error would still use dies first. -/
def elabCleanup (ctx : Ctx) (ways : List Way) (exits : Exits) (live : List Place)
    (normal : List Place × List Stmt) (noBlock : List Place → List Place × List Stmt) : List Stmt :=
  wayCopies (ways.map fun w => (w, atWay ctx exits live w ++ (noBlock (ctx.sl.wayDest w)).2))
    (drops ctx.owned (diff exits.raised normal.1) (fun _ => true) ++ normal.2)

/-- What the first block of an `if` headed by `c` gives before the slots
live before the `if` are known: the slots live before it, `live`, for a
protected body, which is elaborated later, and the elaborated `block`
otherwise. -/
def firstArm (c : Expr) (live : Exits → List Place → List Place)
    (block : Exits → List Place → List Place × List Stmt) (exits : Exits) (after : List Place) :
    List Place × List Stmt :=
  if guardedHead c then (live exits after, []) else block exits after

/-- The slots live once the condition of a branch or a loop is read, given
those live on the two ways from there: those live on either way, with the
assigned parts of a slot that dies as the run takes the other way, since the
slot must be whole to die (#1592). -/
def edgesLive (sl : Slots) (l r : List Place) : List Place :=
  let live := union l r
  union live (heldBy sl (union (diff live l) (diff live r)) [])

mutual
/-- The places that die as the statement `s` raises, on the way to the
handler or the cleanup around it: those destroyed at the start of the
branches that stand for these ways (`edge`). An error in a protected body
goes to its own handler or cleanup first. -/
def raiseDrops (s : Stmt) : List Place :=
  match s with
  | .ifElse (.temp x _) a _ => if x == "$afterRaise" || x == "$beforeRaise" then a.filterMap dropOf else []
  | .ifElse c a b =>
    if c == .call "$try" [] || c == .call "$finally" [] then raiseDropsBlock b
    else raiseDropsBlock a ++ raiseDropsBlock b
  | .whileLoop _ body => raiseDropsBlock body
  | _ => []

/-- The same for the statements of a block. -/
def raiseDropsBlock (b : List Stmt) : List Place :=
  match b with
  | [] => []
  | s :: rest => raiseDrops s ++ raiseDropsBlock rest
end

/-- The variables around the explicit protected body `b` that hold a value
which dies as an error leaves `b`, in no order. -/
def raisedGone (env : TyEnv) (b : List Stmt) : List Place :=
  let b := match b with
    | [.ifElse (.call "$success" []) body _] | [.ifElse (.call "$leaving" []) body _] => body
    | b => b
  (raiseDropsBlock b).filter fun p => (env.lookup (rootOf p)).isSome

/-- The slots `ctx.owned` in the order they die where a way out of the test `c` starts: first
those that `c` reads last, which are not `live` on any way, and then those that another way
reads. A test that is an operation has destroyed the first by then, and one that is a place
destroys nothing itself (#1592). -/
def testOrder (ctx : Ctx) (c : Expr) (live : List Place) : List Place :=
  let read := uses ctx.sl c
  let last p := read.contains p && !live.contains p
  ctx.owned.filter last ++ ctx.owned.filter (!last ·)

/-- Completes an `if` from its two block traversals, the second first: the
first takes where the ways out of a protected body go (`Slots.armExits`).
Under `$try`, an error goes to the slots live at the start of the handler;
under `$finally`, each way goes to those that the cleanup uses when it goes on
from there. A value that the handler does not use dies before it, also one
that the body gave a variable (`raisedGone`). A cleanup is elaborated once for each of
the `ways` out of its body (`elabCleanup`), and the
handlers inside the protected body spare what it uses (`spareFor`). The slots
live before a protected body and before a cleanup come from `yesLive` and
`noLive`, so that finding where the ways go traverses neither block again. A
branch that cannot run, `run`, keeps nothing alive (`runArms`). What dies
when a case of a `match` fails dies before it jumps to the cases after it,
so nothing dies on the way into these. -/
def elabIfWith (ctx : Ctx) (c : Expr) (run : Bool × Bool) (ways : List Way) (after : List Place)
    (yesLive : Exits → List Place → List Place) (noLive : List Place → List Place)
    (yesBlock : Exits → List Place → List Place × List Stmt)
    (noBlock : List Place → List Place × List Stmt) : List Place × List Stmt :=
  let sl := ctx.sl
  let no := noBlock after
  let fin := c == .call "$finally" [] || c == .call "$leaving" []
  let exits := sl.armExits c noLive after
  let keep := if fin then exits.raised else no.1
  let yes := firstArm c yesLive yesBlock exits (blockEnd c no.1 after)
  let arms := runArms run yes.1 no.1
  let branches := union arms.1 arms.2
  let edges := edgesLive (sl.armParts c) arms.1 arms.2
  let c' := elabExpr ctx true c edges
  let avail := diff (diff (union c'.uses edges) (moves sl c))
    (c'.dropped ++ consumedIn ctx c)
  let live := union (uses sl c) branches
  (union live (heldBy (sl.armParts c) (union (diff live arms.1) (diff live arms.2)) []),
    if fin then
      let body := yesBlock exits no.1
      [.ifElse c'.out (body.2.map (spareFor keep))
        (elabCleanup ctx ways exits (union live (raisedGone ctx.env body.2)) no noBlock)]
    else if guardedHead c then
      let body := yesBlock exits (blockEnd c no.1 after)
      let done := if c == .call "$try" [] then diff live after else []
      let onError := drops ctx.owned
        (diff (if c == .call "$success" [] then [] else union live (raisedGone ctx.env body.2)) keep)
        (fun _ => true)
      .ifElse c'.out body.2 (onError ++ no.2) :: drops ctx.owned done (fun _ => true)
    else [.ifElse c'.out
    (drops (testOrder ctx c branches) (diff avail yes.1) (fun _ => true) ++ yes.2)
    (drops (testOrder ctx c branches) (if c == casesHead then [] else diff avail no.1) (fun _ => true) ++ no.2)])

/-- Completes a loop from its entry liveness and recursive body traversal.
Removes condition temporaries from the head, installs the loop's own exit
destinations and supplies that context and head to the adapter. A returned
Boolean reference keeps its origins until the condition is read, before
either edge releases them. A temporary of the condition that the body keeps
(`keepBlock`) dies on the other edge. The adapter elaborates the source body. -/
def elabLoopWith (ctx : Ctx) (c : Expr) (entry after : List Place)
    (runBody : Ctx → List Place → List Place × List Stmt) : List Place × List Stmt :=
  let sl := ctx.sl
  let head := diff entry (tempsIn c)
  let loop := runBody { ctx with sl := sl.atLoop after head } head
  -- Read a returned Boolean reference before either loop edge releases its origins.
  let origins := locSlots ctx.prog sl ctx.env c
  let c' := elabExpr ctx false c (union origins (edgesLive sl loop.1 after))
  let gone := c'.dropped ++ consumedIn ctx c
  let held := union origins (diff (tempsIn c) (diff (tempsIn c) loop.1))
  let avail := (diff (diff (union head held) (moves sl c)) gone).filter (!underAny gone ·)
  let order := testOrder ctx c (union loop.1 after)
  (entry, .whileLoop c'.out (drops order (diff avail loop.1) (fun _ => true) ++ loop.2) ::
    drops order (diff avail after) (fun _ => true))

end MojoGrimoire.Elab
