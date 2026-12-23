import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run
import MojoGrimoireProofs.Soundness.ScalarFunctions
import MojoGrimoireProofsTest.Soundness.Fragments

/-! Element reads in scalar operands of the shared grammar. An index may
call a function that changes a scalar, and an element may be an argument of
a call or of a construction, but an element is excluded from a
`mut` argument and a scalar receiver belongs to the separate `Int`
indexing case. -/

namespace MojoGrimoireTest.Soundness.ListElementRuns

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab MojoGrimoire.Interp MojoGrimoire.Parse
open MojoGrimoire.Soundness

/-- Whether `runOpFunctions` covers the program: it is in the shared
fragment, source syntax, accepted, and
elaborated only by adding the ends of its values. -/
private def covered (p : Program) : Bool :=
  decide (OpFunctions p) && p.structs.all StructDecl.sourceSyntax && p.funs.all FunDecl.sourceSyntax &&
    (checkProgram p matches .ok ()) && stripProgram (elabProgram p) == p

private def expressionReads : String :=
  "def bump(mut i: Int) -> Int:\n    i = i + 1\n    return i\n\n" ++
  "def get(n: Int) -> Int:\n    var xs: List[Int] = [n]\n    return xs[0]\n\n" ++
  "def main():\n    var xs: List[Int] = [3, 5, 7]\n    var flags: List[Bool] = [True, False]\n" ++
  "    var i: Int = 0\n    var ys: List[Int] = [xs[0], xs[1]]\n    ys[0] + bump(i)\n" ++
  "    print(xs[bump(i)] + ys[0], flags[1])\n    print(get(xs[ys[0] - 3]), i, len(xs[0]))\n"

#guard (parse expressionReads).toOption.any fun p =>
  covered p && MojoGrimoire.Interp.run p 1000 == .finished ["10 False", "3 2 1"]

private def constructedFromElements : String :=
  "@fieldwise_init\nstruct P:\n    var a: Int\n    var b: Bool\n\n" ++
  "def total(p: P, k: Int) -> Int:\n    var xs: List[Int] = [p.a, k]\n    if p.b:\n        return xs[0]\n    return xs[1]\n\n" ++
  "def main():\n    var xs: List[Int] = [3, 5]\n    var flags: List[Bool] = [True, False]\n" ++
  "    print(total(P(xs[0], flags[0]), xs[1]), total(P(xs[0], flags[1]), xs[1]))\n"

#guard (parse constructedFromElements).toOption.any fun p =>
  covered p && MojoGrimoire.Interp.run p 1000 == .finished ["3 5"]

private def outOfBounds : String :=
  "def main():\n    var xs: List[Int] = [1]\n    var i: Int = 3\n    print(i)\n    print(xs[i])\n"

#guard (parse outOfBounds).toOption.any fun p =>
  covered p && MojoGrimoire.Interp.run p 1000 == .failed .indexOutOfBounds ["3"]

private def elementStatement : String :=
  "def bump(mut i: Int) -> Int:\n    i = i + 1\n    return i\n\n" ++
  "def main():\n    var xs: List[Int] = [3, 5]\n    var i: Int = 0\n" ++
  "    xs[bump(i)]\n    print(i)\n    xs[bump(i)]\n    print(xs[0])\n"

#guard (parse elementStatement).toOption.any fun p =>
  covered p && MojoGrimoire.Interp.run p 1000 == .failed .indexOutOfBounds ["1"]

private def mutableElement : String :=
  "def bump(mut i: Int):\n    i = i + 1\n\ndef main():\n    var xs: List[Int] = [1]\n    bump(xs[0])\n    print(xs[0])\n"

#guard (parse mutableElement).toOption.any fun p =>
  !decide (OpFunctions p) && (checkProgram p matches .ok ()) && MojoGrimoire.Interp.run p 1000 == .finished ["2"]

private def scalarIndex : String :=
  "def main():\n    var i: Int = 2\n    print(i[0])\n"

#guard (parse scalarIndex).toOption.any fun p =>
  !decide (OpFunctions p) && (checkProgram p matches .ok ())

end MojoGrimoireTest.Soundness.ListElementRuns
