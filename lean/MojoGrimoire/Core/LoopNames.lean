import MojoGrimoire.Core.Syntax

/-!
The variable that holds the element of a loop over an iterator of the program,
between the iterator that gives it and the loop's own name for it (#2047).
-/

namespace MojoGrimoire.Core

/-- What starts the name of the variable that holds what `__next__` gives, until
the name of the loop takes it. No program can write it. -/
def nextName : Name := "$next"

/-- Whether the place `p` is the variable that holds what `__next__` gives. It
builds its value there, though it may raise: the loop has no variable for the
result to move to. -/
def isNextElement (p : Place) : Bool :=
  match p with
  | .var x => x.startsWith nextName
  | _ => false

end MojoGrimoire.Core
