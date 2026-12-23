import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run
import MojoGrimoireProofs.Soundness.ScalarFunctions

/-!
Programs of scalar functions that call each other. Each parses to call
statements with no arguments, lies in the fragment `ScalarFunctions`, is
source syntax, is accepted, and elaborates to itself but for the
ends of its values. A call that never returns runs out of fuel.
-/

namespace MojoGrimoireTest.Soundness.Calls

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab MojoGrimoire.Interp MojoGrimoire.Parse
open MojoGrimoire.Soundness

/-- Whether the source parses to a program of the fragment that is source
syntax, accepted, and
elaborated only by adding the ends of its values. -/
private def covered (source : String) : Bool :=
  match parse source with
  | .ok p => p.structs.isEmpty && p.funs.all scalarFun && p.funs.all FunDecl.sourceSyntax &&
      (checkProgram p matches .ok ()) && stripProgram (elabProgram p) == p
  | .error _ => false

/-- The outcome of checking and running the source with the given fuel. -/
private def outcome (source : String) (fuel : Nat) : Option Outcome :=
  (parse source).toOption.map (MojoGrimoire.Interp.run · fuel)

private def branchesAndLoops : String :=
  "def g():\n    print(7)\n\ndef main():\n    var x: Int = 1\n    if x > 0:\n        g()\n" ++
  "    while x < 3:\n        x = x + 1\n        g()\n    print(x)\n"

private def selfRecursive : String := "def main():\n    var x: Int = 1\n    main()\n"

private def mutualPair : String := "def f():\n    g()\n\ndef g():\n    f()\n\ndef main():\n    f()\n"

private def countdown : String :=
  "def tick():\n    print(1)\n\ndef twice():\n    tick()\n    tick()\n\ndef main():\n    twice()\n    print(2)\n"

-- A call statement parses to a call with no arguments.
#guard (parse branchesAndLoops).toOption.any fun p =>
  p.funs.any fun fd => fd.body.any (· == .ifElse (.binary .gt (.place (.var "x")) (.int 0))
    [.expr (.call "g" [])] [])

#guard covered branchesAndLoops
#guard covered selfRecursive
#guard covered mutualPair
#guard covered countdown

#guard outcome branchesAndLoops 1000 == some (.finished ["7", "7", "7", "3"])
#guard outcome countdown 1000 == some (.finished ["1", "1", "2"])
#guard (outcome selfRecursive 1000).any (· matches .failed .outOfFuel _)
#guard (outcome mutualPair 1000).any (· matches .failed .outOfFuel _)

-- Calls with no matching function are rejected, so the fragment's
-- theorem says nothing about them.
#guard !covered "def main():\n    h()\n"
#guard !covered "def main():\n    len()\n"
#guard !covered "def main():\n    range()\n"

end MojoGrimoireTest.Soundness.Calls
