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

/-- What two sets of edges leave, clause by clause. -/
def joinTries : List Clause → List Clause → List Clause
  | a :: as, b :: bs =>
    { a with raised := joinEdges a.raised b.raised, returned := joinEdges a.returned b.returned } ::
      joinTries as bs
  | as, [] => as
  | [], bs => bs

/-- What the state `s` leaves for a point outside a body around which `n`
variables are in scope: those variables, and the invalidated references
among them. -/
def edgeTo (s : State) (n : Nat) : LoopEdge :=
  let ended := s.vars.take (s.vars.length - n)
  (s.vars.drop (s.vars.length - n), s.stale.filter fun x => !ended.any (·.name == x))

/-- Leaves by the error edge of the operation that `checkRaises` marked,
if it can be reached: the edge joins what the edges to the innermost
clause leave so far; outside every `try` and `finally` it leaves the
function, and a `mut` parameter left without its value is a use of an
uninitialized value there. The variables that the edge leaves behind end on
it, so each must be one that may be destroyed (`checkAbandoned`), and the
fields that `__init__` has built so far too. -/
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
    set { s with raising := false,
                 tries := { c with raised := some (joinEdge c.raised (edgeTo s c.depth)) } :: rest }
  | [] => flowCheck do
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
(`checkExit`) when there is none (#1460). The point after it cannot be
reached. -/
def leaveReturn (prog : Program) : CheckM Unit := do
  let s ← get
  match returnEdge s s.tries with
  | none => checkExit prog
  | some (n, tries) =>
    if s.live then
      for v in s.vars.take (s.vars.length - n) do checkEnd prog v
      modify ({ · with tries })
  modify ({ · with live := false })

/-- The state in which a clause starts that the edges `edge` reach,
from the state `s` before the protected body: what they leave, or a
point that cannot be reached when none does. -/
def onEdge (s : State) : Option LoopEdge → State
  | none => { s with live := false }
  | some (vs, st) => { s with vars := vs, stale := st, live := true }

end MojoGrimoire.Check
