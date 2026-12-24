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

/-- Goes on by the way `w` after a cleanup. -/
def leaveBy (prog : Program) : Way → CheckM Unit
  | .returned => leaveReturn prog
  | .exit k => checkLoopExit prog k
  | .raised | .around => do
    modify ({ · with raising := true })
    leaveEdge prog

/-- Checks a cleanup, `clause`, for the way `w`, which its body leaves by
`edge`. The result of a `return`, if it is a value, waits in a variable of
its own meanwhile, which the caller takes when the cleanup ends. -/
def checkWay (prog : Program) (sig : FunDecl) (clause : CheckM Unit) (w : Way) (edge : LoopEdge) :
    CheckM Unit := do
  let s ← get
  let held := w == .returned && sig.origin.isNone
  let vars := if leavesFunction w s.tries then edge.1.map (endDying prog) else edge.1
  set { onEdge s (some (if held then resultState sig :: vars else vars, edge.2)) with path := some w }
  clause
  if held then modify fun s => { s with vars := s.vars.drop 1 }
  leaveBy prog w

/-- Checks a `finally` of the function `sig`: the protected body, and then
its cleanup, `clause`, for each way that leaves the body, in the flow phase,
and for its normal end. A `break` or a `continue` in the body goes to the
cleanup first, so there it leaves an edge as in a loop's body. -/
def checkFinally (prog : Program) (sig : FunDecl) (body clause : CheckM Unit) : CheckM Unit := do
  let s0 ← get
  let depth := s0.vars.length
  set { s0 with tries := { depth, cleanup := true } :: s0.tries,
                loop := s0.loop.map fun _ => depth, breaks := none, continues := none }
  body
  let s1 ← get
  set { s1 with tries := s1.tries.drop 1, loop := s0.loop, breaks := s0.breaks, continues := s0.continues }
  if s1.phase == .flow then
    let ways := [(Way.returned, s1.tries.head?.bind (·.returned)), (.exit .breakLoop, s1.breaks),
      (.exit .continueLoop, s1.continues), (.raised, s1.tries.head?.bind (·.raised))]
    for (w, edge) in ways do
      if let some edge := edge then checkWay prog sig clause w edge
  restoreKeeping { s1 with loop := s0.loop, path := none }
  clause
  modify ({ · with path := s0.path })

/-- The clauses `tries` around a body whose own clause, the first, only its
other ways out go to: its error edges go to the next one. -/
def passErrors : List Clause → List Clause
  | own :: next :: outer => { next with raised := joinEdges next.raised own.raised } :: outer
  | tries => tries.drop 1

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
  let tries := passErrors s1.tries
  let outer := { s1 with tries := tries.drop 1, raises := sig.raises, loop := s0.loop }
  set { outer with breaks := s0.breaks, continues := s0.continues }
  if s1.phase == .flow then
    let ways := [(Way.returned, s1.tries.head?.bind (·.returned)), (.exit .breakLoop, s1.breaks),
      (.exit .continueLoop, s1.continues)]
    for (w, edge) in ways do
      if let some edge := edge then checkWay prog sig clause w edge
  restoreKeeping { outer with path := none }
  clause
  modify fun s => { s with path := s0.path, raises := s0.raises, tries := tries.take 1 ++ s.tries }

end MojoGrimoire.Check
