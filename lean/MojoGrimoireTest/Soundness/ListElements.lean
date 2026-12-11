import MojoGrimoire.Interp.Run
import MojoGrimoire.Core.Source
import MojoGrimoireTest.Soundness.Fragments

/-!
Programs that read and change the elements of list locals, the second
version of the fragment of list locals, `ListFunctions.v2`, which
`ListFunctions` now is. Each covered program is outside the first version,
`ListFunctions.v1`, inside `ListFunctions.v2`, source syntax, accepted and its own elaboration. The outputs are the reference
compiler's (1.3.0.dev2026111905); where a run stops at an index out of
bounds, the compiler's stops there too, after the same output. A negative
constant index, an index that is no initialized `Int`, a list used before
it has a value and an element of the wrong type are rejected, as the
compiler rejects them. An element passed `mut`, and `pop` inside an
operand, are outside the fragment.
-/

namespace MojoGrimoireTest.Soundness.ListElements

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab MojoGrimoire.Interp MojoGrimoire.Parse
open MojoGrimoire.Soundness MojoGrimoireTest.Soundness.Fragments

/-- Whether the source parses to a program that the second version
covers and the first, `ListFunctions.v1`, does not, which is source
syntax, accepted and its own elaboration. -/
private def newlyCovered (source : String) : Bool :=
  inFragment "ListFunctions.v2" source &&
    match parse source with
    | .ok p => !decide (ListFunctions.v1 p) &&
        p.structs.all StructDecl.sourceSyntax && p.funs.all FunDecl.sourceSyntax &&
        (checkProgram p matches .ok ()) && elabProgram p == p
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

private def reads : String :=
  "def main():\n    var xs: List[Int] = [10, 20, 30]\n    var i: Int = 1\n" ++
  "    print(xs[0], xs[i], xs[i + 1], xs[len(xs) - 1])\n"

private def nested : String :=
  "def main():\n    var xs: List[Int] = [2, 0, 1]\n" ++
  "    print(xs[xs[xs[0]]], len(xs[0]))\n"

private def boolElems : String :=
  "def main():\n    var bs: List[Bool] = [True, False]\n    if bs[0] and not bs[1]:\n" ++
  "        print(bs[0], bs[1] or bs[0])\n    while bs[1]:\n        print(0)\n"

private def readLate : String :=
  "def bump(mut x: Int) -> Int:\n    x = x + 1\n    return x\n\n\ndef main():\n" ++
  "    var xs: List[Int] = [10, 20, 30]\n    var i: Int = 0\n" ++
  "    print(xs[i] + bump(i), i)\n    var ys: List[Int] = [xs[i], bump(i), xs[i]]\n" ++
  "    print(ys[0], ys[1], ys[2])\n"

private def arguments : String :=
  "def add(a: Int, var b: Int) -> Int:\n    b = b + a\n    return b\n\n\n" ++
  "def last(n: Int) -> Int:\n    var xs: List[Int] = [n, n + 1]\n    return xs[1]\n\n\n" ++
  "def main():\n    var xs: List[Int] = [1, 2]\n    var x: Int = xs[0]\n    x = xs[1]\n" ++
  "    print(add(xs[0], xs[1]), last(xs[1]), x, -xs[1], xs[0] < xs[1])\n"

private def readLoop : String :=
  "def sum(n: Int) -> Int:\n    var xs: List[Int] = [n, n * 2, n * 3]\n" ++
  "    var i: Int = 0\n    var t: Int = 0\n    while i < len(xs):\n" ++
  "        t = t + xs[i]\n        i = i + 1\n    return t\n\n\ndef main():\n" ++
  "    print(sum(2), sum(sum(1)))\n"

private def calledIndex : String :=
  "def bump(mut x: Int) -> Int:\n    x = x + 1\n    return x\n\n\ndef main():\n" ++
  "    var xs: List[Int] = [10, 20, 30]\n    var i: Int = 0\n" ++
  "    print(xs[bump(i)], xs[bump(i)], i)\n    print(xs[0] == xs[bump(i) - 3])\n"

private def shortCircuit : String :=
  "def main():\n    var xs: List[Int] = [1, 2]\n    var i: Int = 9\n" ++
  "    if i < len(xs) and xs[i] > 0:\n        print(1)\n    else:\n        print(2)\n"

private def callStatement : String :=
  "def show(x: Int, b: Bool):\n    print(x, b)\n\n\ndef main():\n" ++
  "    var xs: List[Int] = [10, 20]\n    var bs: List[Bool] = [False, True]\n" ++
  "    show(xs[1], bs[1])\n"

private def expressionStatements : String :=
  "def bump(mut x: Int) -> Int:\n    x = x + 1\n    return x\n\n\ndef main():\n" ++
  "    var xs: List[Int] = [10, 20]\n    var i: Int = 0\n" ++
  "    i\n    xs[0]\n    xs[1] + bump(i)\n    print(i)\n"

private def assignElems : String :=
  "def bump(mut x: Int) -> Int:\n    x = x + 1\n    return x\n\n\ndef main():\n" ++
  "    var xs: List[Int] = [10, 20, 30]\n    var i: Int = 0\n    xs[i] = xs[2] + 1\n" ++
  "    xs[bump(i)] = bump(i)\n    print(xs[0], xs[1], xs[2], i)\n"

private def appendPop : String :=
  "def main():\n    var xs: List[Int] = List[Int]()\n    xs.append(1)\n" ++
  "    xs.append(len(xs) + 1)\n    xs.append(xs[0] * 10)\n    var y: Int = xs.pop()\n" ++
  "    xs.pop()\n    var z: Int = 0\n    z = xs.pop(0)\n    print(len(xs), y, z)\n"

private def changeBools : String :=
  "def main():\n    var bs: List[Bool] = [True]\n    bs.append(False)\n" ++
  "    bs[0] = not bs[1]\n    var b: Bool = bs.pop()\n    print(b, bs[0], len(bs))\n"

private def wholeList : String :=
  "def main():\n    var xs: List[Int]\n    xs = [1, 2]\n    xs = List[Int]()\n" ++
  "    xs.append(7)\n    xs = [xs[0], 8]\n    print(len(xs), xs[0], xs[1])\n"

private def assignOrder : String :=
  "def shrink(mut n: Int) -> Int:\n    n = 0\n    return 9\n\n\ndef main():\n" ++
  "    var xs: List[Int] = [1, 2, 3]\n    var i: Int = 2\n    xs[i] = shrink(i)\n" ++
  "    print(xs[0], xs[1], xs[2], i)\n"

-- Elements are read wherever a scalar goes, located where they stand among
-- the operands and read once every operand is evaluated; they are assigned,
-- added and taken out, and a whole list is assigned a literal.
#guard newlyCovered reads
#guard newlyCovered nested
#guard newlyCovered boolElems
#guard newlyCovered readLate
#guard newlyCovered arguments
#guard newlyCovered readLoop
#guard newlyCovered calledIndex
#guard newlyCovered shortCircuit
#guard newlyCovered callStatement
#guard newlyCovered expressionStatements
#guard newlyCovered assignElems
#guard newlyCovered appendPop
#guard newlyCovered changeBools
#guard newlyCovered wholeList
#guard newlyCovered assignOrder
#guard outcome reads 10000 == some (.finished ["10 20 30 30"])
#guard outcome nested 10000 == some (.finished ["0 1"])
#guard outcome boolElems 10000 == some (.finished ["True True"])
#guard outcome readLate 10000 == some (.finished ["11 1", "20 2 30"])
#guard outcome arguments 10000 == some (.finished ["3 3 2 -2 True"])
#guard outcome readLoop 10000 == some (.finished ["12 36"])
#guard outcome calledIndex 10000 == some (.finished ["20 30 2", "True"])
#guard outcome shortCircuit 10000 == some (.finished ["2"])
#guard outcome callStatement 10000 == some (.finished ["20 True"])
#guard outcome expressionStatements 10000 == some (.finished ["1"])
#guard outcome assignElems 10000 == some (.finished ["31 2 30 2"])
#guard outcome appendPop 10000 == some (.finished ["0 10 1"])
#guard outcome changeBools 10000 == some (.finished ["False True 1"])
#guard outcome wholeList 10000 == some (.finished ["2 7 8"])
#guard outcome assignOrder 10000 == some (.finished ["1 2 9 0"])

private def pastEnd : String :=
  "def say(x: Int) -> Int:\n    print(x)\n    return x\n\n\ndef main():\n" ++
  "    var xs: List[Int] = [1, 2]\n    var i: Int = 5\n    print(7)\n" ++
  "    print(xs[i], say(3))\n"

private def computedNegative : String :=
  "def main():\n    var xs: List[Int] = [1, 2]\n    var i: Int = 0\n" ++
  "    print(xs[i - 1])\n"

private def constantPastEnd : String :=
  "def main():\n    var xs: List[Int] = [1, 2]\n    print(xs[2])\n"

private def emptyList : String :=
  "def f() -> Int:\n    var xs: List[Int] = List[Int]()\n    return xs[0]\n\n\n" ++
  "def main():\n    print(1)\n    print(f())\n"

private def assignPastEnd : String :=
  "def main():\n    var xs: List[Int] = [1, 2]\n    var i: Int = 2\n    print(0)\n" ++
  "    xs[i] = 5\n"

private def popEmpty : String :=
  "def main():\n    var xs: List[Int] = [1]\n    xs.pop()\n    print(len(xs))\n" ++
  "    xs.pop()\n"

private def popPastEnd : String :=
  "def main():\n    var xs: List[Int] = [1, 2, 3]\n    var i: Int = 5\n    xs.pop(i)\n"

private def popNegative : String :=
  "def main():\n    var xs: List[Int] = [1, 2, 3]\n    xs.pop(-1)\n    print(len(xs))\n"

-- An index out of bounds is permitted: the run stops there.
#guard newlyCovered pastEnd
#guard newlyCovered computedNegative
#guard newlyCovered constantPastEnd
#guard newlyCovered emptyList
#guard newlyCovered assignPastEnd
#guard newlyCovered popEmpty
#guard newlyCovered popPastEnd
#guard newlyCovered popNegative
#guard outcome pastEnd 10000 == some (.failed .indexOutOfBounds ["7"])
#guard outcome computedNegative 10000 == some (.failed .indexOutOfBounds [])
#guard outcome constantPastEnd 10000 == some (.failed .indexOutOfBounds [])
#guard outcome emptyList 10000 == some (.failed .indexOutOfBounds ["1"])
#guard outcome assignPastEnd 10000 == some (.failed .indexOutOfBounds ["0"])
#guard outcome popEmpty 10000 == some (.failed .indexOutOfBounds ["0"])
#guard outcome popPastEnd 10000 == some (.failed .indexOutOfBounds [])
#guard outcome popNegative 10000 == some (.failed .indexOutOfBounds [])

private def negativeConstant : String :=
  "def main():\n    var xs: List[Int] = [1, 2]\n    print(xs[-1])\n"

private def negativeInCallee : String :=
  "def f() -> Int:\n    var xs: List[Int] = [1, 2]\n    return xs[-1]\n\n\n" ++
  "def main():\n    print(f())\n"

private def negativeAssign : String :=
  "def main():\n    var xs: List[Int] = [1, 2]\n    xs[-1] = 5\n"

private def boolIndex : String :=
  "def main():\n    var xs: List[Int] = [1, 2]\n    print(xs[True])\n"

private def uninitIndex : String :=
  "def main():\n    var xs: List[Int] = [1, 2]\n    var i: Int\n    print(xs[i])\n"

private def uninitList : String :=
  "def main():\n    var xs: List[Int]\n    xs.append(1)\n    print(len(xs))\n"

private def appendMisfit : String :=
  "def main():\n    var xs: List[Int] = [1]\n    xs.append(True)\n"

private def popMisfit : String :=
  "def main():\n    var bs: List[Bool] = [True]\n    var y: Int = bs.pop()\n"

-- Each of these programs is in the fragment, and rejected.
#guard inFragment "ListFunctions.v2" negativeConstant
#guard (rejection negativeConstant).any (· matches .negativeIndex _)
#guard inFragment "ListFunctions.v2" negativeInCallee
#guard (rejection negativeInCallee).any (· matches .negativeIndex _)
#guard inFragment "ListFunctions.v2" negativeAssign
#guard (rejection negativeAssign).any (· matches .negativeIndex _)
#guard inFragment "ListFunctions.v2" boolIndex
#guard (rejection boolIndex).any (· matches .noMatchingMethod ..)
#guard inFragment "ListFunctions.v2" uninitIndex
#guard (rejection uninitIndex).any (· matches .uninitializedUse _)
#guard inFragment "ListFunctions.v2" uninitList
#guard (rejection uninitList).any (· matches .uninitializedUse _)
#guard inFragment "ListFunctions.v2" appendMisfit
#guard (rejection appendMisfit).any (· matches .typeMismatch ..)
#guard inFragment "ListFunctions.v2" popMisfit
#guard (rejection popMisfit).any (· matches .typeMismatch ..)

private def popAtElement : String :=
  "def main():\n    var xs: List[Int]\n    var c: Bool = True\n    xs = [1, 2, 3]\n" ++
  "    var y: Int = xs.pop(xs[0])\n    print(y, len(xs))\n"

private def appendElement : String :=
  "def main():\n    var xs: List[Int]\n    var c: Bool = True\n    xs = [1, 2]\n" ++
  "    xs.append(xs[0])\n    print(len(xs), xs[2])\n"

private def elementOfSameList : String :=
  "def main():\n    var xs: List[Int]\n    var c: Bool = True\n    xs = [1, 0, 7]\n" ++
  "    xs[xs[0]] = xs[2]\n    print(xs[0], xs[1], xs[2])\n"

private def assignedInBoth : String :=
  "def main():\n    var xs: List[Int]\n    var c: Bool = True\n    if c:\n" ++
  "        xs = [1]\n    else:\n        xs = [2, 3]\n    xs[0] = 5\n" ++
  "    print(len(xs), xs[0])\n"

-- A list declared with no value is assigned on every path before it is used;
-- an element of a list is an index or a value of the same list.
#guard newlyCovered assignedInBoth
#guard outcome assignedInBoth 10000 == some (.finished ["1 5"])
#guard newlyCovered elementOfSameList
#guard outcome elementOfSameList 10000 == some (.finished ["1 7 7"])
#guard newlyCovered appendElement
#guard outcome appendElement 10000 == some (.finished ["3 1"])
#guard newlyCovered popAtElement
#guard outcome popAtElement 10000 == some (.finished ["2 2"])

private def assignUninitList : String :=
  "def main():\n    var xs: List[Int]\n    var c: Bool = True\n    xs[0] = 1\n"

private def assignedInOneBranch : String :=
  "def main():\n    var xs: List[Int]\n    var c: Bool = True\n    if c:\n" ++
  "        xs = [1]\n    xs[0] = 5\n"

private def assignedInLoop : String :=
  "def main():\n    var xs: List[Int]\n    var c: Bool = True\n    while c:\n" ++
  "        xs = [1]\n        c = False\n    xs[0] = 5\n"

private def wrongElementType : String :=
  "def main():\n    var xs: List[Int]\n    var c: Bool = True\n    xs = [1]\n" ++
  "    xs[0] = True\n"

private def wrongLiteralType : String :=
  "def main():\n    var xs: List[Int]\n    var c: Bool = True\n    xs = [True]\n"

-- A list used on a path where it has no value, and a value of the wrong
-- type, are rejected.
#guard inFragment "ListFunctions.v2" assignUninitList
#guard (rejection assignUninitList).any (· matches .uninitializedUse _)
#guard inFragment "ListFunctions.v2" assignedInOneBranch
#guard (rejection assignedInOneBranch).any (· matches .uninitializedUse _)
#guard inFragment "ListFunctions.v2" assignedInLoop
#guard (rejection assignedInLoop).any (· matches .uninitializedUse _)
#guard inFragment "ListFunctions.v2" wrongElementType
#guard (rejection wrongElementType).any (· matches .typeMismatch ..)
#guard inFragment "ListFunctions.v2" wrongLiteralType
#guard (rejection wrongLiteralType).any (· matches .noMatchingInit _)

private def passedMut : String :=
  "def bump(mut x: Int) -> Int:\n    x = x + 1\n    return x\n\n\ndef main():\n" ++
  "    var xs: List[Int] = [1, 2]\n    print(bump(xs[0]), xs[0])\n"

private def popInOperand : String :=
  "def build(n: Int) -> Int:\n    var xs: List[Int] = List[Int]()\n    var k: Int = 0\n" ++
  "    while k < n:\n        xs.append(k * k)\n        k = k + 1\n    var t: Int = 0\n" ++
  "    while len(xs) > 0:\n        t = t + xs.pop()\n    return t\n\n\ndef main():\n" ++
  "    print(build(4))\n"

private def popInArgument : String :=
  "def main():\n    var xs: List[Int] = [1, 2, 3]\n    xs.append(xs.pop())\n" ++
  "    print(len(xs), xs[2])\n"

-- An element passed `mut`, and `pop` inside an operand or an argument,
-- are accepted and run, but are outside the fragment.
#guard !inFragment "ListFunctions.v2" passedMut
#guard outcome passedMut 10000 == some (.finished ["2 2"])
#guard !inFragment "ListFunctions.v2" popInOperand
#guard outcome popInOperand 10000 == some (.finished ["14"])
#guard !inFragment "ListFunctions.v2" popInArgument
#guard outcome popInArgument 10000 == some (.finished ["3 3"])

end MojoGrimoireTest.Soundness.ListElements
