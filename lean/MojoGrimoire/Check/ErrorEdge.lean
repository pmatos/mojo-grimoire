import MojoGrimoire.Check.Exit

/-!
The error edges of a body (#1593). An operation that can raise has two
ways out: its normal end, and an error edge to the clause of the
innermost `try` or `finally` around it, or else out of the function. The
edge carries the state of every variable at the step where it leaves,
once the operation's moves are done, so a handler starts from what the
edges that reach it leave, joined, and a handler that no edge reaches
cannot be reached.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- What two sets of edges leave, frame by frame (`joinEdge`). -/
def joinTries : List (Nat × Option LoopEdge) → List (Nat × Option LoopEdge) →
    List (Nat × Option LoopEdge)
  | (n, a) :: as, (_, b) :: bs =>
    (n, match a, b with
      | none, e | e, none => e
      | some e, some f => some (joinEdge (some e) f)) :: joinTries as bs
  | as, [] => as
  | [], bs => bs

/-- Leaves by the error edge of the operation that `checkRaises` marked,
if it can be reached: the edge joins what the edges to the innermost
clause leave so far; outside every `try` and `finally` it leaves the
function, and a `mut` parameter left without its value is a use of an
uninitialized value there. -/
def leaveEdge : CheckM Unit := do
  let s ← get
  unless s.raising do return
  set { s with raising := false }
  unless s.live do return
  match s.tries with
  | (n, e) :: rest =>
    let ended := s.vars.take (s.vars.length - n)
    let edge : LoopEdge := (s.vars.drop (s.vars.length - n),
      s.stale.filter fun x => !ended.any (·.name == x))
    set { s with raising := false, tries := (n, some (joinEdge e edge)) :: rest }
  | [] => flowCheck do
    for v in s.vars.reverse do
      if v.access == .mutable then
        if let some u := v.uninit.head? then throw (.uninitializedUse (partPlace v.name u))

/-- The state in which a clause starts that the edges `edge` reach,
from the state `s` before the protected body: what they leave, or a
point that cannot be reached when none does. -/
def onEdge (s : State) : Option LoopEdge → State
  | none => { s with live := false }
  | some (vs, st) => { s with vars := vs, stale := st, live := true }

end MojoGrimoire.Check
