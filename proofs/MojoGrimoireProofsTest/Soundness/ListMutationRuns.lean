import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run
import MojoGrimoireProofs.Soundness.ScalarFunctions

/-! A list mutation may change its list root and the scalars used to
compute its operands. The assignment must fix its index before the value
changes the same scalar again. -/

namespace MojoGrimoireTest.Soundness.ListMutationRuns

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab MojoGrimoire.Interp MojoGrimoire.Parse
open MojoGrimoire.Soundness

private def listMutations : String :=
  "def bump(mut cursor: Int) -> Int:\n    var old = cursor\n    cursor += 1\n    return old\n\n" ++
  "def main():\n    var xs: List[Int]\n    xs = [10, 20, 30]\n    var cursor = 0\n" ++
  "    xs[bump(cursor)] = 100 + bump(cursor)\n    xs.append(44)\n    var tail = xs.pop()\n" ++
  "    var middle = 0\n    middle = xs.pop(1)\n    xs.pop()\n    print(xs[0], cursor, tail, middle)\n"

#guard (parse listMutations).toOption.any fun p =>
  p.funs.all FunDecl.sourceSyntax && p.funs.all (opFun p) && stripProgram (elabProgram p) == p &&
    MojoGrimoire.Interp.run p 1000 == .finished ["101 2 44 20"]

end MojoGrimoireTest.Soundness.ListMutationRuns
