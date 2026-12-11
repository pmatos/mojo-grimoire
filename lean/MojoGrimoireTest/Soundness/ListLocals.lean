import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run
import MojoGrimoire.Soundness.ScalarFunctions
import MojoGrimoireTest.Soundness.Fragments

/-!
Programs of functions with list locals, `List[Int]` and `List[Bool]`
declared from a literal or `List[u]()` and read through `len`. Each
covered program parses into the first version of the fragment,
`ListFunctions.v1`, and into `ListFunctions`, is source syntax, is
accepted, and elaborates to itself, so the soundness theorem
`soundListFunctions` covers it. The outputs are the reference compiler's
(1.3.0.dev2026111905). A list variable used anywhere but as the argument
of the standard library's `len` is outside the first version, also when it is
passed to a function named `len` that the program declares; the rejections
pinned are the compiler's too.
-/

namespace MojoGrimoireTest.Soundness.ListLocals

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab MojoGrimoire.Interp MojoGrimoire.Parse
open MojoGrimoire.Soundness

/-- Whether the parsed program is in the first version of the fragment:
`ListFunctions.v1` as a Boolean. -/
private def inFragment (p : Program) : Bool :=
  p.structs.all (fun sd => !declaresDestructor sd && elabStruct p sd == sd) &&
    p.funs.all (listFun p) && p.funs.all (blockFree p ·.body)

/-- Whether the source parses to a program of the first version and of
`ListFunctions` that is source syntax, accepted, and its own elaboration. -/
private def covered (source : String) : Bool :=
  match parse source with
  | .ok p => inFragment p && decide (ListFunctions p) &&
      p.structs.all StructDecl.sourceSyntax && p.funs.all FunDecl.sourceSyntax &&
      (checkProgram p matches .ok ()) && elabProgram p == p
  | .error _ => false

/-- Whether the source parses to a program outside the fragment. -/
private def outside (source : String) : Bool :=
  match parse source with
  | .ok p => !inFragment p
  | .error _ => false

/-- The error the checker rejects the source with, if it parses. -/
private def rejection (source : String) : Option CheckError :=
  match parse source with
  | .ok p => match checkProgram p with
    | .ok () => none
    | .error r => some r.error
  | .error _ => none

/-- The outcome of checking and running the source with the given fuel. -/
private def outcome (source : String) (fuel : Nat) : Option Outcome :=
  (parse source).toOption.map (MojoGrimoire.Interp.run · fuel)

private def lengths : String :=
  "def main():\n    var xs: List[Int] = [1, 2, 3]\n" ++
  "    var e: List[Bool] = List[Bool]()\n    print(len(xs), len(e))\n"

private def elements : String :=
  "def bump(mut x: Int) -> Int:\n    x = x + 1\n    return x\n\n\ndef main():\n" ++
  "    var x: Int = 1\n    var xs: List[Int] = [x, bump(x), x]\n    print(len(xs), x)\n"

private def scopes : String :=
  "def main():\n    var xs: List[Int] = [1, 2]\n    if len(xs) > 1:\n" ++
  "        var ys: List[Bool] = [True]\n        print(len(ys))\n    print(len(xs))\n"

private def loop : String :=
  "def f() -> Int:\n    var xs: List[Int] = [1, 2, 3, 4]\n    return len(xs)\n\n\n" ++
  "def main():\n    var n: Int = 0\n    while n < 3:\n        var zs: List[Int] = [n]\n" ++
  "        n = n + len(zs) + f()\n    print(n)\n"

private def bools : String :=
  "def main():\n    var x: Int = 2\n    var b: Bool = False\n" ++
  "    var bs: List[Bool] = [True, x > 1, not b, b]\n    var n: Int = 0\n" ++
  "    while n < len(bs):\n        n = n + 1\n    print(n, len(bs) == 4)\n"

private def recursion : String :=
  "def count(k: Int) -> Int:\n    var xs: List[Int] = List[Int]()\n    if k > 0:\n" ++
  "        var ys: List[Int] = [k, k - 1]\n        return len(ys) + count(k - 1)\n" ++
  "    return len(xs)\n\n\ndef main():\n    print(count(3))\n"

private def lengthsOfLengths : String :=
  "def main():\n    var xs: List[Int] = [1, 2]\n" ++
  "    var xs2: List[Int] = [len(xs), len(xs) * 2]\n    print(len(xs2))\n"

private def emptyLiteral : String :=
  "def main():\n    var xs: List[Int] = []\n    var ys: List[Bool] = [True]\n" ++
  "    print(len(xs), len(ys))\n"

private def besideStruct : String :=
  "struct Point(Movable):\n    var x: Int\n    var y: Int\n\n" ++
  "    def __init__(out self, x: Int, y: Int):\n        self.x = x\n        self.y = y\n\n" ++
  "    def sum(self) -> Int:\n        return self.x + self.y\n\n\n" ++
  "def main():\n    var xs: List[Int] = [1, 2, 3]\n    print(len(xs))\n"

#guard covered lengths
#guard covered besideStruct
#guard covered emptyLiteral
#guard covered elements
#guard covered scopes
#guard covered loop
#guard covered bools
#guard covered recursion
#guard covered lengthsOfLengths

-- The elements run left to right, each call with its effects, and a list
-- may be declared in a branch, a loop or a recursive function.
#guard outcome lengths 1000 == some (.finished ["3 0"])
#guard outcome besideStruct 1000 == some (.finished ["3"])
#guard outcome emptyLiteral 1000 == some (.finished ["0 1"])
#guard outcome elements 1000 == some (.finished ["3 2"])
#guard outcome scopes 1000 == some (.finished ["1", "2"])
#guard outcome loop 1000 == some (.finished ["5"])
#guard outcome bools 1000 == some (.finished ["4 True"])
#guard outcome recursion 10000 == some (.finished ["6"])
#guard outcome lengthsOfLengths 1000 == some (.finished ["2"])

private def misfit : String :=
  "def main():\n    var xs: List[Int] = [1, True]\n    print(len(xs))\n"

private def uninitElement : String :=
  "def main():\n    var x: Int\n    var xs: List[Int] = [x]\n    print(len(xs))\n"

-- An element of another type fits no initializer, and an element read
-- before it is initialized is rejected, as the compiler rejects them.
#guard (rejection misfit).any (· matches .noMatchingInit _)
#guard (rejection uninitElement).any (· matches .uninitializedUse _)

private def printed : String :=
  "def main():\n    var xs: List[Int] = [1]\n    print(xs)\n"

private def declaredLen : String :=
  "def len(a: Int) -> Int:\n    return a * 10\n\n\n" ++
  "def main():\n    var xs: List[Int] = [1, len(2)]\n    print(len(3))\n"

private def declaredLenOfList : String :=
  "def len(a: Int) -> Int:\n    return a\n\n\n" ++
  "def main():\n    var xs: List[Int] = [1]\n    print(len(xs))\n"

-- A program may declare a function named `len` beside a list local, when
-- it passes no list variable to it. Passing one is outside the fragment,
-- and rejected.
#guard covered declaredLen
#guard outcome declaredLen 1000 == some (.finished ["30"])
#guard outside declaredLenOfList
#guard rejection declaredLenOfList == some (.typeMismatch .int (.list .int))

private def readLate : String :=
  "def bump(mut x: Int) -> Int:\n    x = x + 1\n    return x\n\n\ndef main():\n" ++
  "    var x: Int = 1\n    var xs: List[Int] = [x, bump(x), x]\n    print(xs, x)\n"

-- A list variable read anywhere but by `len` is outside the fragment.
#guard outside printed
#guard outside readLate

-- The elements of `elements`, printed: each is read once every element is
-- evaluated, so both `x` see what `bump` wrote, as the compiler reads them.
#guard outcome readLate 1000 == some (.finished ["[2, 2, 2] 2"])

private def noFunctions : Program := { structs := [], funs := [] }

-- A list variable is avoided only as the argument of `len`, and with no
-- list variables, every expression avoids them.
#guard avoids noFunctions [] (.place (.var "xs"))
#guard !avoids noFunctions ["xs"] (.place (.var "xs"))
#guard avoids noFunctions ["xs"] (.call "len" [.place (.var "xs")])

end MojoGrimoireTest.Soundness.ListLocals
