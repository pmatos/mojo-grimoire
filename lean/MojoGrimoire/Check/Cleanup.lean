import MojoGrimoire.Check.ErrorEdge

/-!
The checking of a `finally` (#1460). Its cleanup runs on every way out of
the protected body: at its normal end, and when an error, a `return`, a
`break` or a `continue` leaves it. Each way has its own state: a variable
that the body moves before it returns is gone for the cleanup only on that
way. So the cleanup is checked once for each way that is taken, from what
the edges of that way leave, joined, and then the way goes on: to the next
cleanup around it, to its loop, to the handler of its error, or out of the
function.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The pending result of a `return` while a cleanup runs: an owned
variable that holds the value. -/
def resultState (sig : FunDecl) : VarState :=
  ⟨resultName, sig.result, .owned, [], [], [[]], [], []⟩

/-- The variable `v` in a cleanup on a way out of the function: each field
of a parameter that the function destroys has ended by then. -/
def endDying (prog : Program) (v : VarState) : VarState :=
  if v.access == .dying then
    { v with uninit := (fieldNames prog v.ty).map ([·]), moved := [], held := [], touched := [], pieces := [] }
  else v

/-- Whether the way `w` leaves the function, with the clauses `outer` around
its cleanup: a `return` does, and an error that no `try` around it catches. -/
def leavesFunction (w : Way) (outer : List Clause) : Bool :=
  match w with
  | .returned => true
  | .raised => outer.all (·.cleanup)
  | .exit _ | .around => false

/-- Goes on by the way `w` after a cleanup, an error with one of the type `t`. -/
def leaveBy (prog : Program) (t : Ty) : Way → CheckM Unit
  | .returned => leaveReturn prog
  | .exit k => checkLoopExit prog k
  | .raised | .around => do
    modify ({ · with raising := true, errorKind := t })
    leaveEdge

/-- Checks a cleanup, `clause`, for the way `w`, which its body leaves by
`edge`, with an error of the type `t`. The result of a `return`, if it is a value, waits in a variable of
its own meanwhile, which the caller takes when the cleanup ends. -/
def checkWay (prog : Program) (sig : FunDecl) (clause : CheckM Unit) (t : Ty) (w : Way) (edge : LoopEdge) :
    CheckM Unit := do
  let s ← get
  let held := w == .returned && sig.origin.isNone
  let vars := if leavesFunction w s.tries then edge.1.map (endDying prog) else edge.1
  set { onEdge s (some (if held then resultState sig :: vars else vars, edge.2)) with path := some w }
  clause
  if held then modify fun s => { s with vars := s.vars.drop 1 }
  leaveBy prog t w

/-- Goes by the way `w`, which leaves a body by `edge`, with an error of the type
`t`: in the flow phase through its cleanup, `clause` (`checkWay`), and past it in
the type phase, where only the points that can be reached matter. A function
that needs a `return` needs it even if the cleanup itself returns. -/
def goWay (prog : Program) (sig : FunDecl) (clause : CheckM Unit) (t : Ty) (w : Way) (edge : LoopEdge) :
    CheckM Unit := do
  if (← get).phase == .flow then checkWay prog sig clause t w edge
  else
    modify (onEdge · (some edge))
    leaveBy prog t w

/-- Checks a `finally` of the function `sig`: the protected body, and then
its cleanup, `clause`, for each way that leaves the body (`goWay`),
and for its normal end. A `break` or a `continue` in the body goes to the
cleanup first, so there it leaves an edge as in a loop's body. -/
def checkFinally (prog : Program) (sig : FunDecl) (body clause : CheckM Unit) : CheckM Unit := do
  let s0 ← get
  let depth := s0.vars.length
  set { s0 with tries := { depth, cleanup := true, raises := sig.raises.written && s0.tries.all (·.cleanup) } :: s0.tries,
                loop := s0.loop.map fun _ => depth, breaks := none, continues := none }
  body
  let s1 ← get
  set { s1 with tries := s1.tries.drop 1, loop := s0.loop, breaks := s0.breaks, continues := s0.continues }
  let ways := [(Way.returned, s1.tries.head?.bind (·.returned)), (.exit .breakLoop, s1.breaks),
    (.exit .continueLoop, s1.continues)]
  for (w, edge) in ways do
    if let some edge := edge then goWay prog sig clause .unknown w edge
  for (t, edge) in (s1.tries.head?.map (·.raised)).getD [] do
    goWay prog sig clause t .raised edge
  restoreKeeping { s1 with loop := s0.loop, path := none }
  clause
  modify fun s => { (if s.phantom then { phantomOf s with live := s.live } else s) with path := s0.path }

/-- The clauses `tries` around a body whose own clause, the first, only its
other ways out go to, which leave `ends`: its error edges go to the next one. -/
def passErrors (ends : Option LoopEdge) : List Clause → List Clause
  | own :: next :: outer =>
    let raised := own.raised.foldl (fun es (t, e) => addError es t e) next.raised
    { next with raised, phantom := next.phantom || own.phantom, ends } :: outer
  | tries => tries.drop 1

/-- Checks the handler `clause` of a `with` once more, for the other ways out of
its body, which leave `ends` (#1821). The body counts as one that raises an error
there which the `__exit__` does not stop, as the last thing it does. A body that
has no such way out counts as a handler that no error reaches
(`phantomOf`). `s0` is the state before the body. -/
def checkEnds (s0 : State) (ends : Option LoopEdge) (clause : CheckM Unit) : CheckM Unit := do
  let after ← get
  if ends.isNone then return ← set { after with tries := after.tries.modifyHead ({ · with phantom := true }) }
  let inside := { s0 with handling := true, caught := [] }
  restoreKeeping (if s0.phantom then phantomOf inside else onEdge inside ends)
  clause
  restoreKeeping after

/-- Checks a `$leaving` of the function `sig` (#1821): the protected body of a
`with`, and `clause`, which runs at its normal end and as a `return`, a
`break` or a `continue` leaves it, each a way of its own as in
`checkFinally`. The errors of the body go to the handler around it, which
does not catch those of `clause`. -/
def checkLeaving (prog : Program) (sig : FunDecl) (body clause : CheckM Unit) : CheckM Unit := do
  let s0 ← get
  let depth := s0.vars.length
  set { s0 with tries := { depth, cleanup := true } :: s0.tries,
                loop := s0.loop.map fun _ => depth, breaks := none, continues := none }
  body
  let s1 ← get
  let ends := [s1.tries.head?.bind (·.returned), s1.breaks, s1.continues].foldl joinEdges
    (if s1.live then some (edgeTo s1 depth) else none)
  let tries := passErrors ends s1.tries
  let outer := { s1 with tries := tries.drop 1, raises := sig.raises, loop := s0.loop }
  set { outer with breaks := s0.breaks, continues := s0.continues }
  let ways := [(Way.returned, s1.tries.head?.bind (·.returned)), (.exit .breakLoop, s1.breaks),
    (.exit .continueLoop, s1.continues)]
  for (w, edge) in ways do
    if let some edge := edge then goWay prog sig clause .unknown w edge
  restoreKeeping { outer with path := none }
  clause
  modify fun s => { s with path := s0.path, raises := s0.raises, tries := tries.take 1 ++ s.tries }

end MojoGrimoire.Check
