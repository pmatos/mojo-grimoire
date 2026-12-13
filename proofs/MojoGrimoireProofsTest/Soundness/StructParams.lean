import MojoGrimoire.Check.Elaboration
import MojoGrimoireProofs.Soundness.StructFunctionsV1Proof
import MojoGrimoireProofsTest.Soundness.Fragments

/-!
Constructions and forwarded places passed to read-only struct parameters. The tests
exercise source acceptance and the single elaboration from the soundness
statement. Expected output and error classes come from the reference Mojo
compiler.
-/

namespace MojoGrimoireTest.Soundness.StructParams

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp MojoGrimoire.Parse
open MojoGrimoire.Soundness MojoGrimoireTest.Soundness.Fragments

example (prog : Program) (h : StructFunctions.fieldwise prog) : OpFunctions prog :=
  (StructFunctions.fieldwise.included prog h).ops

private def sourceProgram (text : String) : Option SourceProgram :=
  (parse text).toOption.bind SourceProgram.ofCore?

private def newlyCovered (text : String) : Bool :=
  (sourceProgram text).any fun p =>
    decide (StructFunctions.fieldwise p.core) && decide (StructFunctions p.core) &&
      !decide (ListFunctions p.core) &&
      (checkSource p).toOption.any fun ir => ir.core == p.core

private def outside (text : String) : Bool :=
  (sourceProgram text).any fun p =>
    !decide (StructFunctions p.core) && !decide (StructFunctions.fieldwise p.core) &&
      (checkSource p).toOption.isSome

private def outcome (text : String) : Option Outcome := do
  let p ← sourceProgram text
  let ir ← (checkSource p).toOption
  return runMain ir.core 1000

private def rejection (text : String) : Option CheckError := do
  let p ← sourceProgram text
  match checkSource p with
  | .error r => some r.error
  | .ok _ => none

private def directFields : String :=
  "@fieldwise_init\n" ++
  "struct Point(Movable):\n" ++
  "    var x: Int\n" ++
  "    var flag: Bool\n" ++
  "\n" ++
  "def measure(p: Point, extra: Int) -> Int:\n" ++
  "    if p.flag:\n" ++
  "        return p.x + extra\n" ++
  "    return 0\n" ++
  "\n" ++
  "def main():\n" ++
  "    print(measure(Point(4, True), 5), measure(Point(9, False), 2))\n"

private def nestedFields : String :=
  "@fieldwise_init\n" ++
  "struct Inner(Movable):\n" ++
  "    var count: Int\n" ++
  "\n" ++
  "@fieldwise_init\n" ++
  "struct Outer(Movable):\n" ++
  "    var inner: Inner\n" ++
  "    var flag: Bool\n" ++
  "\n" ++
  "def lift(n: Int) -> Int:\n" ++
  "    return n + 2\n" ++
  "\n" ++
  "def inspect(p: Outer) -> Int:\n" ++
  "    var n: Int = lift(p.inner.count)\n" ++
  "    while p.flag and n < 8:\n" ++
  "        n = n + 1\n" ++
  "    return n\n" ++
  "\n" ++
  "def main():\n" ++
  "    print(inspect(Outer(Inner(3), True)), inspect(Outer(Inner(4), False)))\n"

private def fieldwiseBox : String :=
  "@fieldwise_init\nstruct Box(Movable):\n    var count: Int\n\n"

private def callOrder : String :=
  fieldwiseBox ++
  "def step(mut n: Int) -> Int:\n" ++
  "    n = n + 1\n" ++
  "    return n\n" ++
  "\n" ++
  "def combine(p: Box, q: Box, n: Int) -> Int:\n" ++
  "    return p.count * 100 + q.count * 10 + n\n" ++
  "\n" ++
  "def main():\n" ++
  "    var n: Int = 0\n" ++
  "    print(combine(Box(step(n)), Box(step(n)), n), n)\n"

private def badType : String :=
  fieldwiseBox ++
  "def inspect(p: Box) -> Int:\n" ++
  "    return p.count\n" ++
  "\n" ++
  "def main():\n" ++
  "    print(inspect(3))\n"

private def immutableField : String :=
  fieldwiseBox ++
  "def bump(mut n: Int):\n" ++
  "    n = n + 1\n" ++
  "\n" ++
  "def inspect(p: Box):\n" ++
  "    bump(p.count)\n" ++
  "\n" ++
  "def main():\n" ++
  "    inspect(Box(3))\n"

private def forwardBorrow : String :=
  fieldwiseBox ++
  "def inspect(p: Box) -> Int:\n" ++
  "    return p.count\n" ++
  "\n" ++
  "def relay(p: Box) -> Int:\n" ++
  "    return inspect(p)\n" ++
  "\n" ++
  "def main():\n" ++
  "    print(relay(Box(7)))\n"

private def forwardedDecls : String :=
  "@fieldwise_init\n" ++
  "struct Inner(Movable):\n" ++
  "    var count: Int\n" ++
  "\n" ++
  "@fieldwise_init\n" ++
  "struct Outer(Movable):\n" ++
  "    var inner: Inner\n" ++
  "\n" ++
  "def inspect(p: Inner) -> Int:\n" ++
  "    return p.count\n" ++
  "\n" ++
  "def combine(p: Inner, q: Inner) -> Int:\n" ++
  "    return p.count + q.count\n" ++
  "\n" ++
  "def relay(p: Inner) -> Int:\n" ++
  "    return combine(p, p) + inspect(p)\n" ++
  "\n" ++
  "def nested(o: Outer) -> Int:\n" ++
  "    return relay(o.inner) + inspect(o.inner)\n\n"

private def forwardedFields : String :=
  forwardedDecls ++
  "def main():\n" ++
  "    print(relay(Inner(7)), nested(Outer(Inner(4))))\n"

private def mixedBorrow : String :=
  forwardedDecls ++
  "def combine_mut(p: Inner, mut x: Int, q: Inner) -> Int:\n" ++
  "    x = x + p.count\n" ++
  "    return q.count\n" ++
  "\n" ++
  "def again(o: Outer) -> Int:\n" ++
  "    var x: Int = 1\n" ++
  "    var y: Int = combine_mut(o.inner, x, o.inner)\n" ++
  "    return x * 10 + y\n" ++
  "\n" ++
  "def main():\n" ++
  "    print(again(Outer(Inner(4))))\n"

private def repeatedMutable : String :=
  mixedBorrow.replace "mut x: Int, q: Inner" "mut x: Int, q: Inner, mut z: Int"
    |>.replace "x = x + p.count" "x = z + p.count"
    |>.replace "o.inner, x, o.inner)" "o.inner, x, o.inner, x)"

private def wrongBorrow : String :=
  forwardedFields.replace "relay(o.inner) + inspect(o.inner)" "inspect(o)"

private def mutableBorrow : String :=
  forwardedFields.replace "def inspect(p: Inner)" "def inspect(mut p: Inner)"

private def shared (text : String) : Bool :=
  (sourceProgram text).any fun p => decide (OpFunctions p.core)

-- Each newly covered program has unchanged elaboration, belongs to the
-- shared proof and distinguishes v1 from the original public fragment.
private def added (text : String) : Bool :=
  (sourceProgram text).any fun p =>
    addedByStructV1 p.core && (checkSource p).toOption.any fun ir => ir.core == p.core

private def userInitializer : String :=
  "struct Box(Movable):\n" ++
  "    var count: Int\n" ++
  "\n" ++
  "    def __init__(out self, n: Int):\n" ++
  "        self.count = n\n" ++
  "\n" ++
  "def inspect(p: Box) -> Int:\n" ++
  "    return p.count\n" ++
  "\n" ++
  "def main():\n" ++
  "    print(inspect(Box(8)))\n"

-- Mutation before a recursive replacement is visible to the next
-- initializer and to the caller of the outermost construction.
private def recursiveMutable : String :=
  "struct Pair(Movable):\n" ++
  "    var first: Int\n" ++
  "    var last: Int\n" ++
  "\n" ++
  "    def __init__(out self, mut x: Int, n: Int):\n" ++
  "        self.first = n\n" ++
  "        self.last = x\n" ++
  "        x = x + 1\n" ++
  "        if n < 4:\n" ++
  "            return Pair(x, self.first + 1)\n" ++
  "\n" ++
  "def show(p: Pair) -> Int:\n" ++
  "    return p.first * 10 + p.last\n" ++
  "\n" ++
  "def main():\n" ++
  "    var x: Int = 1\n" ++
  "    var y: Int = show(Pair(x, 2))\n" ++
  "    print(y, x)\n"

-- Ordinary calls and construction can invoke each other at smaller fuel.
private def mutualCalls : String :=
  "struct Counter(Movable):\n" ++
  "    var value: Int\n" ++
  "\n" ++
  "    def __init__(out self, n: Int):\n" ++
  "        if n == 0:\n" ++
  "            self.value = 1\n" ++
  "        else:\n" ++
  "            self.value = via(n - 1) + 1\n" ++
  "\n" ++
  "def readCounter(c: Counter) -> Int:\n" ++
  "    return c.value\n" ++
  "\n" ++
  "def via(n: Int) -> Int:\n" ++
  "    return readCounter(Counter(n))\n" ++
  "\n" ++
  "def main():\n" ++
  "    print(via(3))\n"

-- Forward the very same borrowed field on either side of a mutable
-- argument. The initializer writes the old integer into its receiver.
private def borrowedInitializer : String :=
  "@fieldwise_init\n" ++
  "struct Seed(Movable):\n" ++
  "    var n: Int\n" ++
  "\n" ++
  "@fieldwise_init\n" ++
  "struct Packet(Movable):\n" ++
  "    var seed: Seed\n" ++
  "\n" ++
  "struct Box(Movable):\n" ++
  "    var count: Int\n" ++
  "\n" ++
  "    def __init__(out self, left: Seed, mut n: Int, right: Seed):\n" ++
  "        self.count = n\n" ++
  "        n = 9\n" ++
  "\n" ++
  "def inspect(b: Box) -> Int:\n" ++
  "    return b.count\n" ++
  "\n" ++
  "def relay(p: Packet) -> Int:\n" ++
  "    var x: Int = 3\n" ++
  "    var y: Int = inspect(Box(p.seed, x, p.seed))\n" ++
  "    return y * 10 + x\n" ++
  "\n" ++
  "def main():\n" ++
  "    print(relay(Packet(Seed(6))))\n"

-- Both borrows name the same field. Updating the integer reads the
-- initialized receiver and the second borrow.
private def borrowedReads : String :=
  borrowedInitializer.replace "self.count = n" "self.count = left.n + n"
    |>.replace "n = 9" "n = self.count + right.n"
    |>.replace "y * 10" "y * 100"

-- The first call forwards a borrow to an ordinary function. The return
-- forwards both borrows and the changed integer to the same initializer.
private def borrowedRecursion : String :=
  borrowedReads.replace "left.n + n" "add(left, n)"
    |>.replace "n = self.count + right.n"
        "n = self.count + right.n\n        if n < 20:\n            return Box(right, n, left)"
    |>.replace "def inspect" "def add(s: Seed, n: Int) -> Int:\n    return s.n + n\n\ndef inspect"

-- The old receiver must still be readable when evaluating the last
-- argument. The independent return above can clear it first.
private def borrowedReplacement : String :=
  borrowedRecursion.replace "right: Seed" "right: Seed, old: Int"
    |>.replace "n = self.count + right.n" "n = self.count + right.n + old"
    |>.replace "Box(right, n, left)" "Box(right, n, left, self.count)"
    |>.replace "Box(p.seed, x, p.seed)" "Box(p.seed, x, p.seed, 0)"

-- A parameter can supply both a scalar field through two projections
-- in the condition and a nested struct to each kind of call.
private def nestedBorrow : String :=
  borrowedRecursion.replace "left: Seed" "left: Packet"
    |>.replace "add(left, n)" "add(left.seed, n)"
    |>.replace "if n < 20:" "if n < left.seed.n + 14:"
    |>.replace "Box(right, n, left)" "Box(left, n, left.seed)"
    |>.replace "Box(p.seed, x, p.seed)" "Box(p, x, p.seed)"

private def wrongRoot : String :=
  nestedBorrow.replace "add(left.seed, n)" "add(left, n)"

-- A complete receiver can be borrowed here, but the grammar only
-- forwards ordinary read-only struct parameters.
private def receiverBorrow : String :=
  borrowedReads.replace "self.count + right.n" "inspect(self) + right.n"

private def repeatedInitializer : String :=
  borrowedInitializer.replace "right: Seed" "right: Seed, mut m: Int"
    |>.replace "n = 9" "n = m"
    |>.replace "p.seed, x, p.seed)" "p.seed, x, p.seed, x)"

private def indexedInitializer : String :=
  recursiveMutable.replace "var x: Int = 1" "var x: List[Int] = [1]"
    |>.replace "Pair(x, 2)" "Pair(x[0], 2)"
    |>.replace "print(y, x)" "print(y, x[0])"

private def localInitializer : String :=
  userInitializer.replace "self.count = n" "var y: Int = n\n        self.count = y"

private def registerPassable : String :=
  "@fieldwise_init\n" ++
  "struct Box(TrivialRegisterPassable, ImplicitlyCopyable):\n" ++
  "    var count: Int\n" ++
  "\n" ++
  "def inspect(p: Box) -> Int:\n" ++
  "    return p.count\n" ++
  "\n" ++
  "def main():\n" ++
  "    print(inspect(Box(9)))\n"

private def listFrom (setup elem : String) : String :=
  fieldwiseBox ++ "def inspect(p: Box) -> Int:\n" ++ setup ++
  "    var xs: List[Int] = [" ++ elem ++ "]\n    return len(xs)\n\n" ++
  "def main():\n    print(inspect(Box(3)))\n"

private def listFromField : String := listFrom "" "p.count"

private def listFromScalar : String := listFrom "    var count: Int = p.count\n" "count"

#guard newlyCovered directFields
#guard newlyCovered nestedFields
#guard newlyCovered callOrder
#guard newlyCovered listFromScalar

#guard outcome directFields == some (.finished ["9 0"])
#guard outcome nestedFields == some (.finished ["8 6"])
#guard outcome callOrder == some (.finished ["122 2"])
#guard outcome listFromScalar == some (.finished ["1"])

#guard inFragment "StructFunctions.fieldwise" badType
#guard inFragment "StructFunctions.fieldwise" immutableField
#guard inFragment "StructFunctions" badType
#guard inFragment "StructFunctions" immutableField
#guard (rejection badType matches some (.typeMismatch ..))
#guard (rejection immutableField matches some (.immutablePlace ..))

-- The registry exposes both new forms by name.
#guard inFragment "StructFunctions" forwardBorrow
#guard inFragment "StructFunctions" userInitializer
#guard !inFragment "StructFunctions" localInitializer
#guard inFragment "StructFunctions.v1" forwardBorrow
#guard inFragment "StructFunctions.v1" userInitializer
#guard added forwardBorrow
#guard added forwardedFields
#guard outcome forwardedFields == some (.finished ["21 16"])
#guard added mixedBorrow
#guard outcome mixedBorrow == some (.finished ["54"])
#guard shared repeatedMutable
#guard rejection repeatedMutable == some (.argumentExclusivity (.var "x"))
#guard shared wrongBorrow
#guard (rejection wrongBorrow matches some (.typeMismatch ..))
#guard !shared mutableBorrow
#guard (rejection mutableBorrow matches some (.immutablePlace ..))

#guard added userInitializer
#guard added recursiveMutable
#guard outcome recursiveMutable == some (.finished ["43 4"])
#guard added mutualCalls
#guard outcome mutualCalls == some (.finished ["4"])
#guard added borrowedInitializer
#guard outcome borrowedInitializer == some (.finished ["39"])
#guard outcome borrowedReads == some (.finished ["915"])
#guard added borrowedReads
#guard added borrowedRecursion
#guard outcome borrowedRecursion == some (.finished ["2127"])
#guard added borrowedReplacement
#guard outcome borrowedReplacement == some (.finished ["2136"])
#guard added nestedBorrow
#guard outcome nestedBorrow == some (.finished ["2127"])
#guard shared wrongRoot
#guard (rejection wrongRoot matches some (.typeMismatch ..))
#guard !shared receiverBorrow
#guard outside receiverBorrow
#guard outcome receiverBorrow == some (.finished ["915"])
#guard shared repeatedInitializer
#guard rejection repeatedInitializer == some (.argumentExclusivity (.var "x"))
#guard outside indexedInitializer
#guard outcome indexedInitializer == some (.finished ["43 4"])
#guard !shared indexedInitializer
#guard !shared localInitializer
#guard outside localInitializer
#guard outcome localInitializer == some (.finished ["8"])
#guard outside registerPassable
#guard outside listFromField
#guard outcome forwardBorrow == some (.finished ["7"])
#guard outcome userInitializer == some (.finished ["8"])
#guard outcome registerPassable == some (.finished ["9"])
#guard outcome listFromField == some (.finished ["1"])

-- A bad argument type or an exclusive-access conflict belongs to
-- validation. A mutable struct parameter is outside the syntax.
#guard inFragment "StructFunctions.v1" wrongRoot
#guard inFragment "StructFunctions.v1" repeatedInitializer
#guard inFragment "StructFunctions.v1" repeatedMutable
#guard !inFragment "StructFunctions.v1" mutableBorrow

#guard !inFragment "StructFunctions.v1" receiverBorrow
#guard !inFragment "StructFunctions.v1" indexedInitializer
#guard !inFragment "StructFunctions.v1" localInitializer
#guard !inFragment "StructFunctions.v1" registerPassable
#guard !inFragment "StructFunctions.v1" listFromField

end MojoGrimoireTest.Soundness.StructParams
