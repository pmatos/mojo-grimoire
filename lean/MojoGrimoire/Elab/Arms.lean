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
  | .exit _ => []

/-- The explicit cleanup of a `finally`: its copy for each of the `ways` out
of the body, elaborated by `noBlock` for the slots live where the way goes
on to, and that of the body's normal end, `normal`, last. `live` holds what
is live at the statement, and `exits` where the ways out go. On the normal
end, what only an error would still use dies first. -/
def elabCleanup (ctx : Ctx) (ways : List Way) (exits : Exits) (live after : List Place)
    (normal : List Place × List Stmt) (noBlock : List Place → List Place × List Stmt) : List Stmt :=
  wayCopies (ways.map fun w => (w, atWay ctx exits live w ++ (noBlock (ctx.sl.wayDest after w)).2))
    (drops ctx.owned (diff exits.raised normal.1) (fun _ => true) ++ normal.2)

/-- What the first block of an `if` headed by `c` gives before the slots
live before the `if` are known: the slots live before it, `live`, for a
protected body, which is elaborated later, and the elaborated `block`
otherwise. -/
def firstArm (c : Expr) (live : Exits → List Place → List Place)
    (block : Exits → List Place → List Place × List Stmt) (exits : Exits) (after : List Place) :
    List Place × List Stmt :=
  if guardedHead c then (live exits after, []) else block exits after

/-- Completes an `if` from its two block traversals, the second first: the
first takes where the ways out of a protected body go (`Slots.armExits`).
Under `$try`, an error goes to the slots that the handler uses and those
live after the statement; under `$finally`, each way goes to those that the
cleanup uses when it goes on from there. A
protected body keeps its handler's live slots; under `$try` a value that
the handler does not use dies before it, a handler-only one after the last
raising statement (`tryEarly`). A cleanup is elaborated once for each of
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
  let yes := firstArm c yesLive yesBlock exits after
  let arms := runArms run yes.1 no.1
  let branches := union arms.1 arms.2
  let c' := elabExpr ctx true c branches
  let held := heldBy sl (union (diff branches arms.1) (diff branches arms.2)) []
  let avail := diff (diff (union c'.uses (union branches held)) (moves sl c))
    (c'.dropped ++ consumedIn ctx c)
  let live := union (uses sl c) branches
  (union live (heldBy sl (union (diff live arms.1) (diff live arms.2)) []),
    if fin then
      let body := yesBlock exits (union no.1 exits.raised)
      [.ifElse c'.out (body.2.map (spareFor keep)) (elabCleanup ctx ways exits live after no noBlock)]
    else if guardedHead c then
      let body := yesBlock exits (if run.2 then exits.raised else after)
      let done := if c == .call "$try" [] then diff live after else []
      let early := if c == .call "$try" [] then tryEarly ctx.prog ctx.owned (diff no.1 after) body.2
        else (body.2, [])
      let onError := drops ctx.owned (diff (if c == .call "$success" [] then [] else live) keep)
        (fun _ => true)
      .ifElse c'.out early.1 (onError ++ no.2) :: drops ctx.owned (diff done early.2) (fun _ => true)
    else [.ifElse c'.out
    (drops ctx.owned (diff avail yes.1) (fun _ => true) ++ yes.2)
    (drops ctx.owned (if c == casesHead then [] else diff avail no.1) (fun _ => true) ++ no.2)])

/-- Completes a loop from its entry liveness and recursive body traversal.
Removes condition temporaries from the head, installs the loop's own exit
destinations and supplies that context and head to the adapter. A returned
Boolean reference keeps its origins until the condition is read, before
either edge releases them. The adapter elaborates the source body. -/
def elabLoopWith (ctx : Ctx) (c : Expr) (entry after : List Place)
    (runBody : Ctx → List Place → List Place × List Stmt) : List Place × List Stmt :=
  let sl := ctx.sl
  let head := diff entry (tempsIn c)
  let loop := runBody { ctx with sl := sl.atLoop after head } head
  -- Read a returned Boolean reference before either loop edge releases its origins.
  let origins := locSlots ctx.prog sl ctx.env c
  let c' := elabExpr ctx false c (union origins (union loop.1 after))
  let gone := c'.dropped ++ consumedIn ctx c
  let avail := (diff (diff (union head origins) (moves sl c)) gone).filter (!underAny gone ·)
  (entry, .whileLoop c'.out (drops ctx.owned (diff avail loop.1) (fun _ => true) ++ loop.2) ::
    drops ctx.owned (diff avail after) (fun _ => true))

end MojoGrimoire.Elab
