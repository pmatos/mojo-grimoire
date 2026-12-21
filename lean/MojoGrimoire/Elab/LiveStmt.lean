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

/-- The slots in scope in the body `body` of a loop whose `break` goes on
with the slots `brk` and whose `continue` with `cont`: a body with a
`break` or a `continue` of its own records them (`Slots.exits`), and
another keeps the slots of the loop. -/
def Slots.atLoop (sl : Slots) (body : List Stmt) (brk cont : List Place) : Slots :=
  if blockOwnExits body then { sl with exits := { sl.exits with brk := brk, cont := cont } } else sl

/-- A body without a `break` or a `continue` of its own keeps the slots of its loop. -/
theorem Slots.atLoop_quiet (sl : Slots) {body : List Stmt} (h : blockOwnExits body = false)
    (brk cont : List Place) : sl.atLoop body brk cont = sl := by
  simp [Slots.atLoop, h]

/-- Whether `e` is the call of a `raise` statement. -/
def raiseCall : Expr → Bool
  | .call "$raise" _ => true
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
reaches it. The body itself is made explicit with the head at its end and
its `continue` statements. A `raise` uses its message and the slots live
where its error goes (`Slots.raiseDest`): in the protected body of a `try`,
those that the handler uses and those live after the statement; in that of
a `finally`, those that the cleanup uses as the error goes on from it
(`Slots.yesArm`), so the handler's slots are found first (#1593). An `if`
reads, for a branch that cannot run, the slots of the other (`runArms`). -/
def liveStmt (prog : Program) (sl : Slots) (env : TyEnv) (s : Stmt) (after : List Place) : List Place :=
  match s with
  | .pass | .drop _ | .dropIfPresent _ => after
  | .decl x _ init =>
    withHeld sl (union (usesOpt sl init) (diff after (.var x :: sl.partsUnder x))) after
      (sl.partsUnder x)
  | .refDecl _ e => withHeld sl (union (bindUses sl e) after) after []
  | .assign p e =>
    if sl.isSlot p then
      let live := union (union (uses sl e) (sl.above p)) (diff after (sl.defines p))
      -- An old value that the value reads dies at the store, with the parts it holds.
      union (withHeld sl live after (sl.defines p))
        (if (uses sl e).contains p then heldBy sl [p] [] else [])
    else withHeld sl (union (uses sl e) (union (union (sl.of p) (indexUses sl p)) after)) after []
  | .expr (.place p) => withHeld sl (union (locatedUses sl p) after) after []
  | .expr e =>
    if raiseCall e then withHeld sl (union (uses sl e) (sl.raiseDest after)) (sl.raiseDest after) []
    else withHeld sl (union (uses sl e) after) after []
  | .discard e => withHeld sl (union (uses sl e) after) after []
  | .print args => withHeld sl (union (usesList sl args) after) after []
  | .ifElse c a b =>
    let no := liveBlock prog (sl.noArm c) env b after
    let dest := if c == .call "$finally" [] then liveBlock prog (sl.noArm c) env b (sl.raiseDest after)
      else union no after
    let yes := liveBlock prog (sl.yesArm c dest) env a after
    let arms := runArms (armsRun prog c a) yes no
    let live := union (uses sl c) (union arms.1 arms.2)
    union live (heldBy sl (union (diff live arms.1) (diff live arms.2)) [])
  | .whileLoop c body =>
    let start := union (uses sl c) after
    let first := liveBlock prog (sl.inLoop.atLoop body after start) env body start
    let head := union start first
    match heldBy sl (union (diff head first) (diff head after)) [] with
    | [] => head
    | held =>
      let start := union start held
      union start (liveBlock prog (sl.inLoop.atLoop body after start) env body start)
  | .ret value =>
    let live := union (retUses sl value) (sl.atReturn value)
    union live (heldBy sl (diff live (sl.atReturn value)) [])
  | .loopExit .breakLoop => sl.exits.brk
  | .loopExit .continueLoop => sl.exits.cont

/-- The slots live before the block `b`, given those live after it. -/
def liveBlock (prog : Program) (sl : Slots) (env : TyEnv) (b : List Stmt) (after : List Place) : List Place :=
  match b with
  | [] => after
  | s :: rest =>
    let (next, types) := scopeAfter prog sl env s
    liveStmt prog sl env s (liveBlock prog next types rest after)
end

end MojoGrimoire.Elab
