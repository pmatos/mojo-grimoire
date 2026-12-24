import MojoGrimoire.Core.Closure

/-!
Statements with a function inside a function, whose capture list is the error
that the classes `invalidCapture` and `notCaptured` name (#937). They stand at
the end of the `main` of a generated program (`MojoGrimoireGen.Reject`).
-/

namespace MojoGrimoireGen.Reject

open MojoGrimoire.Core

/-- A variable `m0`, and a function `m1` that prints it and captures what the
list `cs` says. -/
def captureOf (cs : List Capture) : List Stmt :=
  [.decl "m0" .unknown (some (.int 1)),
    nestedStmt { name := "m1", captures := some cs } [.print [.place (.var "m0")]]]

/-- The entry `imm m0^`, which moves without `var`. -/
def movedImm : Capture := { mode := "imm^", target := some (.place (.var "m0")) }

/-- Whether a function of `prog` declares one in its body, not within
another statement. -/
def nests (prog : Program) : Bool := prog.funs.any (·.body.any (·.nested?.isSome))

end MojoGrimoireGen.Reject
