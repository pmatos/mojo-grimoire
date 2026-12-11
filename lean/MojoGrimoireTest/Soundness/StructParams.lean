import MojoGrimoire.Check.Elaboration
import MojoGrimoireTest.Soundness.Fragments

/-!
Constructions and forwarded places passed to read-only struct parameters. The tests
exercise source acceptance and the single elaboration from the soundness
statement. Expected output and error classes come from the reference Mojo
compiler.
-/

namespace MojoGrimoireTest.Soundness.StructParams

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp MojoGrimoire.Parse
open MojoGrimoire.Soundness MojoGrimoireTest.Soundness.Fragments

private def sourceProgram (text : String) : Option SourceProgram :=
  (parse text).toOption.bind SourceProgram.ofCore?

private def newlyCovered (text : String) : Bool :=
  (sourceProgram text).any fun p =>
    decide (StructFunctions p.core) && !decide (ListFunctions p.core) &&
      (checkSource p).toOption.any fun ir => ir.core == p.core

private def outside (text : String) : Bool :=
  (sourceProgram text).any fun p =>
    !decide (StructFunctions p.core) && (checkSource p).toOption.isSome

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

private def forwarded (text : String) : Bool :=
  (sourceProgram text).any fun p =>
    decide (OpFunctions p.core) && (checkSource p).toOption.any fun ir => ir.core == p.core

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

#guard inFragment "StructFunctions" badType
#guard inFragment "StructFunctions" immutableField
#guard (rejection badType matches some (.typeMismatch ..))
#guard (rejection immutableField matches some (.immutablePlace ..))

-- The shared proof admits forwarding before the pinned fragment widens.
#guard forwarded forwardBorrow
#guard forwarded forwardedFields
#guard outside forwardedFields
#guard outcome forwardedFields == some (.finished ["21 16"])
#guard forwarded mixedBorrow
#guard outside mixedBorrow
#guard outcome mixedBorrow == some (.finished ["54"])
#guard shared repeatedMutable
#guard rejection repeatedMutable == some (.argumentExclusivity (.var "x"))
#guard shared wrongBorrow
#guard (rejection wrongBorrow matches some (.typeMismatch ..))
#guard !shared mutableBorrow
#guard (rejection mutableBorrow matches some (.immutablePlace ..))

#guard outside forwardBorrow
#guard outside userInitializer
#guard outside registerPassable
#guard outside listFromField
#guard outcome forwardBorrow == some (.finished ["7"])
#guard outcome userInitializer == some (.finished ["8"])
#guard outcome registerPassable == some (.finished ["9"])
#guard outcome listFromField == some (.finished ["1"])

end MojoGrimoireTest.Soundness.StructParams
