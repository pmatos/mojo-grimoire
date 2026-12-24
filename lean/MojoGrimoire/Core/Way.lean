import MojoGrimoire.Core.Syntax

/-!
The ways out of a protected body, and the copies of its cleanup.

The cleanup of a `finally` runs on every way out of its body: at its normal
end, and when an error, a `return`, a `break` or a `continue` leaves it. So
does the jump from a case of a `match` that fails to the next one (#1810),
which no `finally` lies between. A
value dies at its last use on the way that the program takes, so the same
cleanup destroys different values on different ways. The explicit form of a
program therefore holds a copy of the cleanup for each way that its body
can take, each with its own destructions (`wayCopies`), and the copy of the
normal end last.

A copy stands in the first block of an `if` whose condition names its way
(`Way.head`), with the others in the second block. No source program holds
such a condition.
-/

namespace MojoGrimoire.Core

/-- A way out of a body other than its normal end: a `break` or a
`continue` of the loop around it, a jump to the next case of a `match`, an
error, or a `return`. An error of the
`else` clause of a `try` goes `around` the handler beside it. No cleanup has
a copy for that way: past the `try` it is an error like any other (#1593). -/
inductive Way where
  | exit (k : LoopExit)
  | raised
  | returned
  | around
  deriving DecidableEq, Repr

/-- The name of a way in a condition that selects its copy. -/
def Way.name : Way → Name
  | .exit .breakLoop => "$broke"
  | .exit .continueLoop => "$continued"
  | .exit .nextCase => "$failed"
  | .raised => "$raised"
  | .returned => "$returned"
  | .around => "$around"

/-- The ways, in the order in which a cleanup holds their copies. -/
def Way.all : List Way := [.returned, .exit .breakLoop, .exit .continueLoop, .exit .nextCase, .raised, .around]

/-- The condition of the `if` whose first block is the copy of the cleanup
for the way `w`. -/
def Way.head (w : Way) : Expr := .temp w.name (.int 0)

/-- The way that the condition `c` names, if it selects a copy. -/
def wayOf : Expr → Option Way
  | .temp x _ => Way.all.find? (·.name == x)
  | _ => none

/-- The condition for a way names it. -/
@[simp] theorem wayOf_head (w : Way) : wayOf w.head = some w := by
  rcases w with ⟨_ | _ | _⟩ | _ | _ | _ <;> decide

/-- A cleanup with the copies `ws` for their ways and `normal` for the
normal end. -/
def wayCopies (ws : List (Way × List Stmt)) (normal : List Stmt) : List Stmt :=
  ws.foldr (fun (w, b) rest => [.ifElse w.head b rest]) normal

/-- The copy that the cleanup `b` holds for the way `w`, or for the normal
end. A cleanup with no copy for a way has that of the normal end for it. -/
def wayCopy (w : Option Way) (b : List Stmt) : List Stmt :=
  match b with
  | [.ifElse c yes no] => match wayOf c with
    | some v => if w == some v then yes else wayCopy w no
    | none => b
  | b => b

/-- The place that the statement `s` gives a value once its call is done. -/
def filled : Stmt → Option Place
  | .decl x .. => some (.var x)
  | .assign p _ => some p
  | _ => none

end MojoGrimoire.Core
