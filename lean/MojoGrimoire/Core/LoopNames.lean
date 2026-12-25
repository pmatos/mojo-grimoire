import MojoGrimoire.Core.Syntax

/-!
The variable that holds the element of a loop over an iterator of the program,
between the iterator that gives it and the loop's own name for it (#2047), and the
one that holds the iterator.
-/

namespace MojoGrimoire.Core

/-- What starts the name of the variable that holds what `__next__` gives, until
the name of the loop takes it. No program can write it. -/
def nextName : Name := "$next"

/-- What starts the name of the variable that holds the iterator of a loop over a
struct of the program. No program can write it. -/
def iteratorName : Name := "$iterator"

/-- Whether `e` asks the iterator of a loop (`iteratorName`) for an element. -/
def asksNext : Expr → Bool
  | .withDrops e _ _ _ => asksNext e
  | .method (.var it) _ _ | .call _ [.place (.var it)] => it.startsWith iteratorName
  | _ => false

/-- Whether the place `p`, which is given `e`, is the variable that holds what `__next__`
gives, or the name of the loop itself, where the loop runs one round alone (#1825). It
builds its value there, though it may raise: the loop has no variable for the
result to move to. -/
def isNextElement (p : Place) (e : Expr) : Bool :=
  asksNext e || match p with
  | .var x => x.startsWith nextName
  | _ => false

end MojoGrimoire.Core
