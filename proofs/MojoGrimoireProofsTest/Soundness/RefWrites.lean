import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run
import MojoGrimoireProofs.Soundness.ScalarFunctions
import MojoGrimoireProofsTest.Soundness.Fragments

/-! Writes through a reference, and a reference passed `mut`, in the
shared grammar. A reference to an `Int` or a `Bool` may be assigned a
scalar operand, `r = e`, which writes the variable it is bound to, and may
be passed to a `mut` parameter as that variable may: the right-hand side
may read the reference or call a function that changes the variable
first, a reference to a reference writes the same variable, and a
reference to a `mut` parameter writes the caller's variable. Passing a
reference and the variable it is bound to, or two references to one
variable, to two `mut` parameters is rejected on both sides, and so is a
write through a reference to a variable with no value. Assigning a list
pop through a reference is accepted and outside the grammar. The expected
outputs are those of the reference compiler. -/

namespace MojoGrimoireTest.Soundness.RefWrites

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab MojoGrimoire.Interp MojoGrimoire.Parse
open MojoGrimoire.Soundness

/-- Whether `runOpFunctions` covers the program: it is in the shared
grammar, source syntax, accepted, and
elaborated only by adding the ends of its values. -/
private def covered (p : Program) : Bool :=
  decide (OpFunctions p) && p.structs.all StructDecl.sourceSyntax && p.funs.all FunDecl.sourceSyntax &&
    (checkProgram p matches .ok ()) && stripProgram (elabProgram p) == p

/-- The program is covered and prints `out`. -/
private def runsCovered (src : String) (out : List String) : Bool :=
  (parse src).toOption.any fun p => covered p && MojoGrimoire.Interp.run p 1000 == .finished out

/-- The program is in the grammar and rejected. -/
private def rejectedInGrammar (src : String) : Bool :=
  (parse src).toOption.any fun p => decide (OpFunctions p) && !(checkProgram p matches .ok ())

private def writesAll : String :=
  "def set(mut a: Int) -> Int:\n    a = 7\n    return 1\n\n" ++
  "def bump(mut a: Int):\n    a = a + 1\n\n" ++
  "def two(mut a: Int, b: Int) -> Int:\n    a = a + b\n    return a\n\n" ++
  "def main():\n    var x: Int = 1\n    ref r = x\n    r = 5\n" ++
  "    print(x, r)\n    r = r + 1\n    print(x)\n    r = set(x) + r\n" ++
  "    print(x, r)\n    bump(r)\n    print(x, r)\n" ++
  "    print(set(r), x)\n    ref q = r\n    q = 3\n    bump(q)\n" ++
  "    print(x, r, q)\n    print(two(r, 10), x)\n" ++
  "    var b: Bool = False\n    ref c = b\n    c = not c\n" ++
  "    print(b)\n    var y: Int = 0\n    ref s = y\n    if c:\n" ++
  "        s = 9\n    while s > 6:\n        s = s - 1\n" ++
  "        bump(r)\n    print(x, y)\n"

#guard runsCovered writesAll ["5 5", "6", "8 8", "9 9", "1 7", "4 4 4", "14 14", "True", "17 6"]

private def throughParam : String :=
  "def bump(mut a: Int):\n    a = a + 1\n\ndef back(mut k: Int):\n" ++
  "    ref r = k\n    r = r * 2\n    bump(r)\n\ndef main():\n" ++
  "    var x: Int = 3\n    back(x)\n    print(x)\n    ref r = x\n" ++
  "    back(r)\n    print(x)\n"

#guard runsCovered throughParam ["7", "15"]

private def readThenMut : String :=
  "def peek(a: Int, mut b: Int):\n    b = a + 1\n\ndef main():\n" ++
  "    var x: Int = 3\n    ref r = x\n    peek(x, r)\n    print(x)\n"

#guard runsCovered readThenMut ["4"]

private def refAndRoot : String :=
  "def two(mut a: Int, mut b: Int):\n    a = 1\n    b = 2\n\n" ++
  "def main():\n    var x: Int = 3\n    ref r = x\n    two(r, x)\n"

#guard rejectedInGrammar refAndRoot

private def twoRefs : String :=
  "def two(mut a: Int, mut b: Int):\n    a = 1\n    b = 2\n\n" ++
  "def main():\n    var x: Int = 3\n    ref r = x\n    ref q = x\n" ++
  "    two(r, q)\n"

#guard rejectedInGrammar twoRefs

private def noValue : String :=
  "def main():\n    var x: Int\n    ref r = x\n    r = 1\n"

#guard rejectedInGrammar noValue

private def popThrough : String :=
  "def main():\n    var x: Int = 3\n    var xs: List[Int] = [1, 2]\n" ++
  "    ref r = x\n    r = xs.pop()\n    print(x)\n"

#guard (parse popThrough).toOption.any fun p =>
  !decide (OpFunctions p) && (checkProgram p matches .ok ()) && MojoGrimoire.Interp.run p 1000 == .finished ["2"]

end MojoGrimoireTest.Soundness.RefWrites
