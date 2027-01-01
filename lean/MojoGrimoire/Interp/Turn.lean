import MojoGrimoire.Interp.Surroundings

/-!
Where the turn of a thread ends (#2069). Threads take turns, and a turn ends
only before a step that the other threads can notice: an operation on an
atomic value, a line of output, and the start of a thread. It also ends when
a thread waits, for the end of another one or for a time. Between two such
steps a thread runs alone, so no other thread finds its work half done.

A program with one thread takes no turns, and none of these steps pauses.
-/

namespace MojoGrimoire.Interp

/-- Ends the turn of the thread when there are others, and goes on when its
next turn comes (#2069). -/
def turn : EvalM Unit := do
  if (← get).threads.others > 0 then Pausing.pause

/-- Ends the turn of the thread, which waits for `w`. -/
def await (w : Wait) : EvalM Unit := do
  modify fun m => { m with threads := { m.threads with wait := some w } }
  Pausing.pause

/-- Lets `n` nanoseconds pass, in which the other threads run. -/
def waitFor (n : Nat) : EvalM Unit := do
  let .ok time ← onSystem fun y => .done (y.clock + n, y) | pure ()
  if (← get).threads.others > 0 then await (.clock time)
  else discard (onSystem fun y => .done ((), { y with clock := time }))

end MojoGrimoire.Interp
