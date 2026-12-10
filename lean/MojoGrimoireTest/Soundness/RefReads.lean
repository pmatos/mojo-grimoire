import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run
import MojoGrimoire.Soundness.ScalarFunctions
import MojoGrimoireTest.Soundness.Fragments

/-! Reads through a reference in the shared grammar. A reference to an
`Int` or a `Bool` may be read wherever a scalar variable may: printed,
in an operator, an initializer, a condition or an index, passed `read`
or `var`, on a line of its own, and returned. A read through a reference
passed `read` is made once every argument is evaluated, so a later
argument that changes the variable is seen, and so is an operand of an
operator. A reference may be the argument of the standard library's
`len`. A read through a reference to a variable with no value is
rejected on both sides. A reference passed `mut` waits for the writes
PR: it is accepted and outside the grammar. The expected outputs are
those of the reference compiler. -/

namespace MojoGrimoireTest.Soundness.RefReads

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab MojoGrimoire.Interp MojoGrimoire.Parse
open MojoGrimoire.Soundness

/-- Whether `runOpFunctions` covers the program: it is in the shared
grammar, source syntax, accepted, and its own elaboration. -/
private def covered (p : Program) : Bool :=
  decide (OpFunctions p) && p.structs.all StructDecl.sourceSyntax && p.funs.all FunDecl.sourceSyntax &&
    (checkProgram p matches .ok ()) && elabProgram p == p

/-- The program is covered and prints `out`. -/
private def runsCovered (src : String) (out : List String) : Bool :=
  (parse src).toOption.any fun p => covered p && MojoGrimoire.Interp.run p 1000 == .finished out

/-- The program is outside the grammar, accepted, and prints `out`. -/
private def runsOutside (src : String) (out : List String) : Bool :=
  (parse src).toOption.any fun p =>
    !decide (OpFunctions p) && (checkProgram p matches .ok ()) && MojoGrimoire.Interp.run p 1000 == .finished out

private def readsAll : String :=
  "def get(a: Int) -> Int:\n    return a\n\ndef own(var a: Int) -> Int:\n" ++
  "    a = a + 1\n    return a\n\ndef set(mut a: Int) -> Int:\n    a = 7\n" ++
  "    return 1\n\ndef two(a: Int, b: Int) -> Int:\n    return a * 10 + b\n\n" ++
  "def back(mut k: Int) -> Int:\n    ref r = k\n    return r\n\ndef main():\n" ++
  "    var x: Int = 1\n    ref r = x\n    print(r)\n    var y: Int = r + 1\n" ++
  "    print(y, get(r), own(r), x)\n    r\n    var xs: List[Int] = [5, 6, 7]\n" ++
  "    print(xs[r])\n    print(two(r, set(x)))\n    print(back(x), x)\n" ++
  "    var b: Bool = True\n    ref c = b\n    if c:\n        print(1)\n" ++
  "    while not c:\n        pass\n    print(-r, r == 7)\n"

#guard runsCovered readsAll ["1", "2 1 2 1", "6", "71", "7 7", "1", "-7 True"]

private def noValue : String :=
  "def main():\n    var x: Int\n    ref r = x\n    print(r)\n"

#guard (parse noValue).toOption.any fun p => decide (OpFunctions p) && !(checkProgram p matches .ok ())

private def changedBefore : String :=
  "def set(mut a: Int) -> Int:\n    a = 7\n    return 1\n\ndef main():\n" ++
  "    var x: Int = 1\n    ref r = x\n    print(set(x) + r)\n" ++
  "    x = 1\n    print(r + set(x))\n"

#guard runsCovered changedBefore ["8", "8"]

private def readAndMut : String :=
  "def mix(a: Int, mut b: Int) -> Int:\n    b = b + 10\n    return a\n\n" ++
  "def main():\n    var x: Int = 1\n    ref r = x\n    print(mix(r, x), x)\n"

#guard runsCovered readAndMut ["1 11"]

private def mutAndRead : String :=
  "def mix(mut b: Int, a: Int) -> Int:\n    b = b + 10\n    return a\n\n" ++
  "def main():\n    var x: Int = 1\n    ref r = x\n    print(mix(x, r), x)\n"

#guard runsCovered mutAndRead ["1 11"]

private def listUses : String :=
  "def main():\n    var xs: List[Int] = [5, 6, 7]\n    var i: Int = 1\n" ++
  "    ref r = i\n    xs[r] = 9\n    xs.append(r)\n    var l: List[Int] = [r, 1]\n" ++
  "    ref q = r\n    print(xs[q], len(xs), l[0])\n    var p: Int = xs.pop(r)\n" ++
  "    print(p)\n    var x: Int\n    ref s = x\n    x = 4\n    print(s)\n"

#guard runsCovered listUses ["9 4 1", "9", "4"]

private def scopes : String :=
  "def main():\n    var x: Int = 1\n    ref r = x\n    if r > 0:\n" ++
  "        ref q = r\n        print(q + r)\n    var b: Bool = False\n" ++
  "    ref c = b\n    while c:\n        pass\n    print(not c, r)\n"

#guard runsCovered scopes ["2", "True 1"]

private def assignFrom : String :=
  "def get(a: Int) -> Int:\n    return a\n\ndef main():\n    var x: Int = 1\n" ++
  "    ref r = x\n    x = r + 1\n    var t: Int = get(r) + r\n    print(x, t, r)\n"

#guard runsCovered assignFrom ["2 4 2"]

private def lenOf : String :=
  "def main():\n    var x: Int = 3\n    ref r = x\n    print(len(r))\n"

#guard runsCovered lenOf ["1"]

private def passedMut : String :=
  "def set(mut a: Int) -> Int:\n    a = 7\n    return 1\n\ndef main():\n" ++
  "    var x: Int = 1\n    ref r = x\n    print(set(r), x)\n"

#guard runsOutside passedMut ["1 7"]

end MojoGrimoireTest.Soundness.RefReads
