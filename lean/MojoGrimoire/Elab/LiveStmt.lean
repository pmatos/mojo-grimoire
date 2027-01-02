import MojoGrimoire.Check.Block
import MojoGrimoire.Elab.Origins
import MojoGrimoire.Elab.Reached

/-!
The slots live before a statement, given those live after it (#304): a
slot is live where some path from there uses it before it is assigned
again or dies. A `return`, a `break`, a `continue` and a `raise` go
elsewhere, so the slots live after them are those where they go
(`Slots.exits`, `Slots.raiseDest`).
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

/-- The assigned parts that the slots `dies` destroy as they die, but those
in `defined`: each part below one of them. A slot destroys the parts it
still holds, so a part that some path leaves in it until it dies is live
up to that point, and its value stays until then (#396). -/
def heldBy (sl : Slots) (dies defined : List Place) : List Place :=
  sl.parts.filter fun q => !defined.contains q && dies.any (belowPlace · q)

/-- The slots live before a simple statement, `live`, with the assigned
parts that the slots dying at it destroy (`heldBy`), but those it defines. -/
def withHeld (sl : Slots) (live after defined : List Place) : List Place :=
  union live (heldBy sl (diff live after) defined)

/-- What the head `c` of a branch stands for: `some true` is the way out of
the statement before it that raises, `some false` that of the one after it. -/
def edgeOf : Expr → Option Bool
  | .temp x _ => if x == "$afterRaise" then some true else if x == "$beforeRaise" then some false else none
  | _ => none

/-- The slots whose assigned parts an `if` headed by `c` holds for those that
die at the start of one of its blocks. The second block of a `try` or of a
`finally` starts from inside the first, where each way out holds what it
needs, so they hold none. An error that leaves an initializer destroys the
fields of `self` one by one, so its way out holds none of them. -/
def Slots.armParts (sl : Slots) (c : Expr) : Slots :=
  { sl with parts :=
      if guardedHead c || c == .call "$finally" [] then []
      else if (edgeOf c).isSome then
        sl.parts.filter fun q => !(sl.returned.any fun p => !sl.result.contains p && belowPlace p q)
      else sl.parts }

/-- Whether `e` is the call of a `raise` statement. -/
def raiseCall : Expr → Bool
  | .call "$raise" _ | .call "$throw" _ => true
  | _ => false

mutual
/-- The slots live before the statement `s`, given those live after it. A
declaration or an assignment to a whole slot defines it, so it is not live
before unless the value uses it. A `ref` binding uses what its expression
evaluates but not a bare or field place it only locates, so a place whose
last use came earlier dies there, even when an unused reference is bound to
it; a subscript or `q^` on the way is read (`bindUses`). A loop's live slots are those of its
condition, those live after it, and those its body uses before defining
them; one pass through the body reaches that fixed point, since the body's
liveness only adds the slots it uses and keeps or removes the others. A
`return` uses its value and the slots that the caller reads (`kept`), but
those its value replaces (`Slots.atReturn`).
Where a slot dies, at a statement, at the start of a branch, of a loop's
body or after the loop, the assigned parts it still holds are live before
(`heldBy`), so that they die with it; the loop's body then runs again with
them live at its end. A `break` goes on with the slots live after the
innermost loop, and a `continue` with those of its next test
(`Slots.atLoop`). The body's liveness is then `X ↦ G ∪ (X ∩ K)` in the
slots `X` live at its end and at its `continue` statements, so the
loop's head, the least `H` with `H = S ∪ G ∪ (H ∩ K)` where `S` is the
condition's and those live after the loop, is `S ∪ G`: one pass from `S`
reaches it. When the condition is never false, only a `break` leaves the
loop, so `S` is the condition's alone, and no slot dies after the test. When it
is never true, the body does not run and uses nothing (#346). The
body itself is made explicit with the head at its end and its `continue`
statements. A `raise` uses its message and the slots live
where its error goes (`Slots.raiseDest`): in the protected body of a `try`,
those that the handler uses and those live after the statement; in that of
a `finally`, those that the cleanup uses as the error goes on from it
(`Slots.armExits`), so the handler's slots are found first (#1593). A
`return`, a `break` or a `continue` in that of a `finally` goes to the
cleanup too, and from there to its own destination (#1460). An `if`
reads, for a branch that cannot run, the slots of the other (`runArms`). -/
def liveStmt (prog : Program) (sl : Slots) (env : TyEnv) (s : Stmt) (after : List Place) : List Place :=
  match s with
  | .pass | .drop _ | .dropIfPresent _ => after
  | .decl x t init =>
    withHeld sl (union (declUses sl t init) (diff after (.var x :: sl.partsUnder x))) after
      (sl.partsUnder x)
  | .refDecl _ e => withHeld sl (union (bindUses sl e) after) after []
  | .assign p e =>
    if sl.isSlot p then
      let live := union (union (uses sl e) (union (sl.above p) (sl.written e))) (diff after (sl.defines p))
      -- An old value that the value reads dies at the store, with the parts it holds.
      union (withHeld sl live after (sl.defines p))
        (if (uses sl e).contains p then heldBy sl [p] [] else [])
    else withHeld sl (union (uses sl e) (union (union (sl.named p) (indexUses sl p)) after)) after []
  | .expr (.place p) => withHeld sl (union (locatedUses sl p) after) after []
  | .expr e =>
    if raiseCall e then withHeld sl (union (uses sl e) sl.raiseDest) sl.raiseDest []
    else withHeld sl (union (uses sl e) after) after []
  | .discard e => withHeld sl (union (discardUses sl e) after) after []
  | .print args => withHeld sl (union (usesList sl args) after) after []
  | .ifElse c a b =>
    let no := liveBlock prog (sl.noArm c) env b after
    let exits := sl.armExits c (liveBlock prog (sl.noArm c) env b) after
    let yes := liveBlock prog (sl.yesArm c exits) env a (blockEnd c no after)
    let arms := runArms (armsRun c) yes no
    let live := union (uses sl c) (union arms.1 arms.2)
    union live (heldBy (sl.armParts c) (union (diff live arms.1) (diff live arms.2)) [])
  | .whileLoop c body =>
    if !canTake c true then union (uses sl c) after
    else if !canTake c false then
      union (uses sl c) (liveBlock prog (sl.atLoop after (uses sl c)) env body (uses sl c))
    else
      let start := union (uses sl c) after
      let first := liveBlock prog (sl.atLoop after start) env body start
      let head := union start first
      match heldBy sl (union (diff head first) (diff head after)) [] with
      | [] => head
      | held =>
        let start := union start held
        union start (liveBlock prog (sl.atLoop after start) env body start)
  | .ret value =>
    let live := union (retUses sl value) (sl.atReturn value)
    union live (heldBy sl (diff live (sl.atReturn value)) [])
  | .loopExit k => sl.exits.at (.exit k)

/-- The slots live before the block `b`, given those live after it. -/
def liveBlock (prog : Program) (sl : Slots) (env : TyEnv) (b : List Stmt) (after : List Place) : List Place :=
  match b with
  | [] => after
  | s :: rest =>
    let (next, types) := scopeAfter prog sl env s
    liveStmt prog sl env s (liveBlock prog next types rest after)
end

end MojoGrimoire.Elab
