import MojoGrimoire.Interp.Eval
import MojoGrimoire.Check.Instantiate
import MojoGrimoire.Elab.Elaborate

/-!
Running a program as the compiler would: check it, elaborate it, and call
`main`. The outcome is what the conformance suite compares with the
compiler's: the class of error that rejects a program, or the lines a run
prints and how the run ends. A run is bounded by its fuel and by the depth
of its calls (`maxDepth`), so that every run ends with a result.
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab

/-- How running a program ends: rejected by the checker, finished with the
lines it printed, or failed with a run-time error after printing some
lines. -/
inductive Outcome where
  | rejected (r : Rejection)
  | finished (output : List String)
  | failed (e : RunError) (output : List String)
  deriving BEq

/-- The levels of the depth of calls that a run may take at once, for the
function bodies under way, `main`'s included, and the values being
destroyed, unless the caller gives another bound: a run that would take
more stops with `outOfFuel` (`nested`, #246). It lies well below the levels
at which a recursion overflows the executable's native stack, the 1 GiB
that the Lean runtime gives `main` by default; a stack made smaller with
`LEAN_STACK_SIZE_KB`, or `main` run on the process stack with
`LEAN_MAIN_USE_THREAD=0`, can overflow first. -/
def maxDepth : Nat := 1000000

/-- Runs `main` of an elaborated program with `fuel`, its function bodies
nested at most `depth` levels deep. -/
def runMain (prog : Program) (fuel : Nat) (depth : Nat := maxDepth) : Outcome :=
  let m : Machine := ⟨#[], #[], depth⟩
  match findFun prog "main" with
  | none => .failed (.stuck "no main") []
  | some fd =>
    match (callFun prog fuel fd []).run m with
    | (.ok _, m') => .finished m'.output.toList
    | (.error (.error e), m') => .failed e m'.output.toList
    | (.error (.returned _), m') => .failed (.stuck "a return outside a call") m'.output.toList

/-- Checks a program, elaborates it and runs it with `fuel`, its function
bodies nested at most `depth` levels deep. -/
def run (prog : Program) (fuel : Nat) (depth : Nat := maxDepth) : Outcome :=
  match checkProgram prog with
  | .error r => .rejected r
  | .ok () => runMain (elabProgram prog) fuel depth

end MojoGrimoire.Interp
