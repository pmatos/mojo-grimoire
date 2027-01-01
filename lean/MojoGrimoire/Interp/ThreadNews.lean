import MojoGrimoire.Interp.Races

/-!
What a thread tells the others during its turn (#2069): the threads that it makes, and what it
waits for at the end. The machine holds it (`MojoGrimoire.Interp.Machine`).
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core

/-- What a thread waits for: the end of the thread whose result comes to the
location `result`, a lock of C whose first number is at `place`, or the time `time` on the clock.
A thread that sets the mark `mark` in the buffer at `buffer`, or jumps to it, waits only to be told (#1947). -/
inductive Wait where
  | thread (result : Nat)
  | lock (place : Ref)
  | clock (time : Nat)
  | mark (buffer mark : Nat)
  | jump (mark : Nat)

/-- A thread that has been made and has not run yet: its number, its function,
the locations of its arguments, and the one that its result comes to. -/
structure NewThread where
  number : Nat
  fd : FunDecl
  args : List Ref
  result : Nat

/-- What the thread that runs tells about the threads (#2069): how many
others have not ended, those that it has made since its turn began, and what
it waits for at the end of its turn. Once there has been more than one thread,
`races` tells who has used which place. -/
structure Threads where
  others : Nat := 0
  made : List NewThread := []
  wait : Option Wait := none
  races : Option Races := none

end MojoGrimoire.Interp
