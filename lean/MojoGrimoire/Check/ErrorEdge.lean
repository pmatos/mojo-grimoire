import MojoGrimoire.Check.Exit

/-!
The edges by which errors and returns leave a body (#1593, #1460). An operation that can raise has two
ways out: its normal end, and an error edge to the clause of the
innermost `try` or `finally` around it, or else out of the function. The
edge carries the state of every variable at the step where it leaves,
once the operation's moves are done, so a handler starts from what the
edges that reach it leave, joined, and a handler that no edge reaches
cannot be reached. A `return` inside the body of a `finally` goes to its
cleanup in the same way, and leaves the function only after it.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- What two sets of edges to one point leave (`joinEdge`). -/
def joinEdges : Option LoopEdge → Option LoopEdge → Option LoopEdge
  | none, e | e, none => e
  | some e, some f => some (joinEdge (some e) f)

/-- What the error edges `es` leave, joined, with one for each type of error. -/
def joinErrors (es : List (Ty × LoopEdge)) : Option LoopEdge :=
  es.foldl (fun a e => some (joinEdge a e.2)) none

/-- The error edges `es` and one more, `e`, of the type `t`. -/
def addError (es : List (Ty × LoopEdge)) (t : Ty) (e : LoopEdge) : List (Ty × LoopEdge) :=
  if es.any (·.1 == t) then es.map fun (u, f) => (u, if u == t then joinEdge (some f) e else f)
  else es ++ [(t, e)]

/-- What two sets of edges leave, clause by clause. -/
def joinTries : List Clause → List Clause → List Clause
  | a :: as, b :: bs =>
    { a with raised := b.raised.foldl (fun es (t, e) => addError es t e) a.raised, phantom := a.phantom || b.phantom, returned := joinEdges a.returned b.returned } ::
      joinTries as bs
  | as, [] => as
  | [], bs => bs

/-- What the state `s` leaves for a point outside a body around which `n`
variables are in scope: those variables, and the invalidated references
among them. -/
def edgeTo (s : State) (n : Nat) : LoopEdge :=
  let ended := s.vars.take (s.vars.length - n)
  (s.vars.drop (s.vars.length - n), s.stale.filter fun x => !ended.any (·.name == x))

/-- The variable `v` in a handler that no error reaches while others are raised:
it holds nothing there, unless it is a `read` parameter passed by value. -/
def phantomState (v : VarState) : VarState :=
  if v.access == .readOnly && v.ty.byValue then v
  else { v with uninit := [[]], moved := [], held := [], touched := [], pieces := [] }

/-- The state `s` in a handler that no error reaches while others are raised, or
that only an error of such a handler reaches: nothing has a value (`phantomState`). -/
def phantomOf (s : State) : State :=
  { s with vars := s.vars.map phantomState, live := true, phantom := true }

/-- Leaves by the error edge of the operation that `checkRaises` marked,
if it can be reached: the edge joins what the edges to the innermost
clause leave so far; outside every `try` and `finally` it leaves the
function, and a `mut` parameter left without its value is a use of an
uninitialized value there. The variables that the edge leaves behind end on
it, so each must be one that may be destroyed (`checkAbandoned`), and the
fields that `__init__` has built so far too. From a handler that no error reaches only the
clause learns of it, and no error is there to wait for a cleanup
whose error leaves the function (#1918). -/
def leaveEdge (prog : Program) : CheckM Unit := do
  let s ← get
  unless s.raising do return
  set { s with raising := false }
  unless s.live do return
  for v in s.vars.take (s.vars.length - (s.tries.head?.map (·.depth)).getD 0) do
    checkAbandoned prog v
    if v.access == .constructing && !v.uninit.isEmpty && holdsMemory prog v then
      flowThrowAt .ends (CheckError.missingExplicitDestruction v.name)
  match s.tries with
  | c :: rest =>
    if s.phantom && c.raises then flowThrow (.uninitializedUse (.var "__error__"))
    if s.phantom then return ← set { phantomOf s with raising := false, tries := { c with phantom := true } :: rest }
    set { s with raising := false,
                 tries := { c with raised := addError c.raised s.errorKind (edgeTo s c.depth) } :: rest }
  | [] => unless s.phantom do flowCheck do
    for v in s.vars.reverse do
      if v.access == .mutable then
        if let some u := v.uninit.head? then throw (.uninitializedUse (partPlace v.name u))

/-- Joins the edge of a `return` in the state `s` to what reaches the
innermost cleanup among `tries`, with how many variables are in scope
outside it, or `none` when no cleanup is around the `return`. -/
def returnEdge (s : State) : List Clause → Option (Nat × List Clause)
  | [] => none
  | c :: rest =>
    if c.cleanup then
      some (c.depth, { c with returned := some (joinEdge c.returned (edgeTo s c.depth)) } :: rest)
    else (returnEdge s rest).map fun (n, rest) => (n, c :: rest)

/-- Leaves by a `return`: to the innermost cleanup around it, where the
variables declared inside its body end, or out of the function
(`checkExit`) when there is none (#1460). No result from a handler that no
error reaches waits for a cleanup whose error could leave the function (#1918).
The point after it cannot be reached. -/
def leaveReturn (prog : Program) : CheckM Unit := do
  let s ← get
  match returnEdge s s.tries with
  | none => checkExit prog
  | some (n, tries) =>
    if s.live then
      if s.phantom && s.tries.any (·.raises) then flowThrow (.uninitializedAtExit resultName)
      for v in s.vars.take (s.vars.length - n) do checkEnd prog v
      modify ({ · with tries })
  modify ({ · with live := false })

/-- The state in which a clause starts that the edges `edge` reach,
from the state `s` before the protected body: what they leave, or a
point that cannot be reached when none does. -/
def onEdge (s : State) : Option LoopEdge → State
  | none => { s with live := false }
  | some (vs, st) => { s with vars := vs, stale := st, live := true }

/-- The edges `es` that reach the handlers of a `try`, and one of no type that
stays when a test of the type has taken the others: it says that some error was
raised. -/
def reachingEdges (es : List (Ty × LoopEdge)) : List (Ty × LoopEdge) :=
  (es.head?.map fun e => (.unknown, e.2)).toList ++ es

/-- The state `s` once a handler has declared the variable at the head of its
scope with the current error: it has no value when none is there (`phantomOf`). -/
def State.holding (s : State) : State :=
  if s.phantom then { s with vars := s.vars.modifyHead phantomState } else s

/-- Restrict reachability without hiding names or suppressing type checks. A
branch that a test of the type of the current error takes starts from what the
edges of its types leave, and one that no error takes from none (`phantomOf`,
#1918). What a statement of such a handler gives a value has it only up to the
next branch, loop or call that may raise. -/
def State.taking (s : State) (c : Expr) (b : Bool) : State :=
  if s.phantom then { phantomOf s with live := s.live && canTake c b } else
  match c with
  | .call "$catch" ts =>
    let (reached, typed) := s.caught.partition (·.1 == .unknown)
    let caught := typed.filter fun e => (operandTypes ts).contains e.1 == b
    let edge := joinErrors caught
    let s := { s with caught := reached ++ caught }
    match edge with
    | none => if reached.isEmpty then s else phantomOf s
    | some (vs, st) =>
      { s with vars := s.vars.take (s.vars.length - vs.length) ++ vs, stale := st, live := true }
  | c => { s with live := s.live && canTake c b }

end MojoGrimoire.Check
