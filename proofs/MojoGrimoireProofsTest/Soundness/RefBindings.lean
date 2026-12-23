import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run
import MojoGrimoireProofs.Soundness.ScalarFunctions
import MojoGrimoireProofsTest.Soundness.Fragments

/-! `ref` bindings in the shared grammar. A function may bind a reference
to a scalar local, to a `mut` parameter or to another reference, in any
block, whether or not the variable holds a value yet, and read through it
(`MojoGrimoireTest.Soundness.RefReads`) and write through it
(`MojoGrimoireTest.Soundness.RefWrites`). A
reference to an `Int` passed by value has no memory origin, and both the
reference compiler and the checker reject it. A reference to a list is
outside the grammar. The expected outputs are those of the reference
compiler. -/

namespace MojoGrimoireTest.Soundness.RefBindings

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab MojoGrimoire.Interp MojoGrimoire.Parse
open MojoGrimoire.Soundness

/-- Whether `runOpFunctions` covers the program: it is in the shared
grammar, source syntax, accepted, and
elaborated only by adding the ends of its values. -/
private def covered (p : Program) : Bool :=
  decide (OpFunctions p) && p.structs.all StructDecl.sourceSyntax && p.funs.all FunDecl.sourceSyntax &&
    (checkProgram p matches .ok ()) && stripProgram (elabProgram p) == p

private def bindings : String :=
  "def main():\n    var x: Int = 1\n    ref r = x\n    ref q = r\n    var flag: Bool = True\n" ++
  "    if flag:\n        ref s = q\n        x = x + 1\n    var n: Int\n    ref u = n\n    n = 5\n" ++
  "    var i: Int = 0\n    while i < 2:\n        ref w = flag\n        i = i + 1\n    print(x, n, i)\n"

#guard (parse bindings).toOption.any fun p =>
  covered p && MojoGrimoire.Interp.run p 1000 == .finished ["2 5 2"]

private def mutParameter : String :=
  "def bump(mut k: Int, flag: Bool):\n    ref r = k\n    k = k + 1\n\n" ++
  "def main():\n    var x: Int = 1\n    bump(x, True)\n    print(x)\n"

#guard (parse mutParameter).toOption.any fun p =>
  covered p && MojoGrimoire.Interp.run p 1000 == .finished ["2"]

private def byValueParameter : String :=
  "def show(k: Int):\n    ref r = k\n    print(k)\n\ndef main():\n    show(3)\n"

#guard (parse byValueParameter).toOption.any fun p =>
  decide (OpFunctions p) && !(checkProgram p matches .ok ())

private def readThrough : String :=
  "def main():\n    var x: Int = 1\n    ref r = x\n    print(r)\n"

#guard (parse readThrough).toOption.any fun p =>
  covered p && MojoGrimoire.Interp.run p 1000 == .finished ["1"]

private def listReference : String :=
  "def main():\n    var xs: List[Int] = [1, 2]\n    ref r = xs\n    print(len(xs))\n"

#guard (parse listReference).toOption.any fun p =>
  !decide (OpFunctions p) && (checkProgram p matches .ok ()) && MojoGrimoire.Interp.run p 1000 == .finished ["2"]

end MojoGrimoireTest.Soundness.RefBindings
