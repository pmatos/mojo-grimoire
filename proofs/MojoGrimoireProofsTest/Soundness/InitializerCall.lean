import MojoGrimoire.Check.Elaboration
import MojoGrimoire.Parse.Infer
import MojoGrimoireProofsTest.Soundness.Fragments

/-!
The two reads of an initializer's result. Exercise a bare return inside
control flow, a recursive value return reading the old receiver, and an
incomplete receiver at a reachable exit.
-/

namespace MojoGrimoireTest.Soundness.InitializerCall

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp MojoGrimoire.Parse MojoGrimoire.Soundness

private def box (body : String) : String :=
  "struct Box(Movable):\n" ++
  "    var n: Int\n" ++
  "    var m: Int\n\n" ++
  "    def __init__(out self, n: Int):\n" ++
  "        self.n = n\n" ++ body ++
  "\ndef readBox(p: Box) -> Int:\n" ++
  "    return p.n * 10 + p.m\n" ++
  "\ndef main():\n" ++
  "    print(readBox(Box(2)), readBox(Box(4)))\n"

private def pairProgram (body main : String) (extra : String := "") : String :=
  "def bump(mut n: Int) -> Int:\n" ++
  "    n = n + 1\n" ++
  "    return n\n\n" ++ extra ++
  "struct Pair(Movable):\n" ++
  "    var first: Int\n" ++
  "    var last: Int\n" ++
  "\n" ++
  "    def __init__(out self, mut x: Int):\n" ++
  "        self.first = " ++ body ++
  "\n" ++
  "def show(p: Pair) -> Int:\n" ++
  "    return p.first * 10 + p.last\n" ++
  "\n" ++
  "def main():\n" ++ main

private def effects (first : String) (extra : String := "") (last : String := "bump(x)")
    (after : String := "") : String :=
  pairProgram (first ++ "\n        x = x + 2\n        self.last = " ++ last ++ "\n" ++ after)
    ("    var x: Int = 3\n" ++
     "    var y: Int = show(Pair(x))\n" ++
     "    print(y, x)\n") extra

-- A construction in main must be admitted by the same grammar as the
-- functions it calls. The original fragment stays fieldwise.
private def shared (text : String) : Bool :=
  ((parse text).toOption.bind SourceProgram.ofCore?).any fun p =>
    MojoGrimoireTest.Soundness.Fragments.addedByStructV1 p.core

private def outcome (text : String) : Option (Sum CheckError Outcome) := do
  let p ← (parse text).toOption.bind SourceProgram.ofCore?
  match checkSource p with
  | .error r => return .inl r.error
  | .ok ir => return .inr (runMain ir.core 1000)

-- The fragment asks that elaboration leave each struct as it is. The ends
-- of values that it adds to an initializer take this program out.
#guard !shared (effects "x + bump(x)")
#guard outcome (effects "bump(x)") == some (.inr (.finished ["47 7"]))
#guard outcome (effects "x + bump(x)") == some (.inr (.finished ["87 7"]))
#guard outcome (effects "plus(bump(x))" "def plus(n: Int) -> Int:\n    return n + 1\n\n") ==
  some (.inr (.finished ["57 7"]))
#guard outcome (effects "both(x, x)" "def both(mut n: Int, mut m: Int) -> Int:\n    return n + m\n\n") ==
  some (.inl (.argumentExclusivity (.var "x")))

private def mix := "def mix(a: Int, b: Int, c: Int) -> Int:\n    return a + b + c\n\n"

#guard outcome (effects "bump(x)" mix "mix(self.first, bump(x), self.first + 1)") ==
  some (.inr (.finished ["56 7"]))
#guard outcome (effects "bump(x)" mix "mix(self.first, bump(x), self.last + 1)") ==
  some (.inl (.uninitializedUse (.field (.var "self") "last")))

private def loopEffects := effects "bump(x)" mix "self.first" (
  "        while x < 9:\n" ++
  "            self.last = mix(self.first, bump(x), self.last)\n" ++
  "        if self.last > 12:\n" ++
  "            self.first = self.last\n")

-- Out for the ends of its values too.
#guard !shared loopEffects
#guard outcome loopEffects == some (.inr (.finished ["440 9"]))

-- Even a false condition commits the change to x.
#guard outcome (effects "bump(x)" mix "self.first" (
  "        if bump(x) > 7:\n" ++
  "            self.last = x\n")) == some (.inr (.finished ["44 7"]))

-- The negative input returns on the third iteration of the first loop.
-- Distinct assignments after each return detect unintended fallthrough.
private def exercise (body : String) :=
  let one := "    y = show(Pair(x))\n    print(y, x)\n"
  outcome (pairProgram ("x\n" ++ body)
    ("    var x: Int = 0\n    var y: Int = show(Pair(x))\n    print(y, x)\n" ++
     "    x = 1\n" ++ one ++ "    x = 2\n" ++ one ++ "    x = 4\n" ++ one ++
     "    x = -1\n" ++ one))

private def early (fill : String) := exercise (
  "        if bump(x) == 1:\n" ++ fill ++
  "            return\n" ++
  "        while x < 4:\n" ++
  "            if x == 2:\n" ++
  "                self.last = self.first\n" ++
  "                return\n" ++
  "            x = bump(x)\n" ++
  "        if x == 4:\n" ++
  "            self.last = x\n" ++
  "        else:\n" ++
  "            self.last = 8\n" ++
  "            return\n" ++
  "        self.first = self.last\n")

#guard early "            self.last = x\n" == some (.inr (.finished ["1 1", "11 2", "44 4", "48 5", "-11 2"]))
#guard early "" == some (.inl (.uninitializedAtExit "self"))

#guard exercise (
  "        while x < 4:\n" ++
  "            if x == 2:\n" ++
  "                self.last = self.first\n" ++
  "                return\n" ++
  "            else:\n" ++
  "                self.last = bump(x)\n" ++
  "                return\n" ++
  "        self.last = 9\n") == some (.inr (.finished ["1 1", "12 2", "22 2", "49 4", "-10 0"]))

-- Both returns skip the final write. An unreachable write is still typed.
private def afterReturn (value : String) := outcome (pairProgram (
  "bump(x)\n        self.last = x\n" ++
  "        if x == 4:\n            return\n            x = " ++ value ++ "\n" ++
  "        else:\n            self.last = bump(x)\n            return\n" ++
  "        x = x + 1\n") (
  "    var x: Int = 3\n    var y: Int = show(Pair(x))\n    print(y, x)\n" ++
  "    y = show(Pair(x))\n    print(y, x)\n"))

#guard afterReturn "bump(x)" == some (.inr (.finished ["44 4", "56 6"]))
#guard afterReturn "True" == some (.inl (.typeMismatch .int .bool))

private def readAfter (body : String) := outcome (box (body ++ "        self.n = self.m\n"))

private def oneArm := "        if n == 4:\n            self.m = self.n + 1\n"

#guard readAfter (oneArm ++ "        else:\n            self.m = self.n + 2\n") ==
  some (.inr (.finished ["44 55"]))
#guard readAfter oneArm == some (.inl (.uninitializedUse (.field (.var "self") "m")))
#guard readAfter ("        while self.n > 2:\n" ++
  "            self.m = self.n\n" ++
  "            self.n = 2\n") == some (.inl (.uninitializedUse (.field (.var "self") "m")))

#guard outcome (box ("        self.m = self.n + 1\n" ++
  "        if n == 4:\n" ++
  "            return Box(self.m)\n")) == some (.inr (.finished ["23 56"]))

#guard outcome (box ("        if n == 4:\n" ++
  "            self.m = self.n + 1\n" ++
  "            return\n")) == some (.inl (.uninitializedAtExit "self"))

private def mixed : String :=
  "@fieldwise_init\n" ++
  "struct Seed(Movable):\n" ++
  "    var n: Int\n" ++
  "\n" ++
  "struct Box(Movable):\n" ++
  "    var n: Int\n" ++
  "\n" ++
  "    def __init__(out self, seed: Seed, mut n: Int):\n" ++
  "        n = n + seed.n\n" ++
  "        self.n = n + 1\n" ++
  "\n" ++
  "def readBox(p: Box) -> Int:\n" ++
  "    return p.n\n" ++
  "\n" ++
  "def main():\n" ++
  "    var n: Int = 3\n" ++
  "    print(readBox(Box(Seed(7), n)), n)\n"

#guard !shared mixed
#guard outcome mixed == some (.inr (.finished ["11 10"]))

private def nested (first : String) : String :=
  "@fieldwise_init\n" ++
  "struct Inner(Movable):\n" ++
  "    var a: Int\n" ++
  "    var b: Int\n" ++
  "\n" ++
  "struct Box(Movable):\n" ++
  "    var payload: Inner\n" ++
  "    var n: Int\n" ++
  "\n" ++
  "    def __init__(out self, mut x: Int):\n" ++
  "        " ++ first ++ "\n" ++
  "        self.payload.b = self.payload.a\n" ++
  "        self.n = 5\n" ++
  "        self.payload.a = self.n\n" ++
  "\n" ++
  "def readBox(p: Box) -> Int:\n" ++
  "    return p.payload.a * 100 + p.payload.b * 10 + p.n\n" ++
  "\n" ++
  "def main():\n" ++
  "    var x: Int = 3\n" ++
  "    print(readBox(Box(x)), x)\n"

#guard !shared (nested "self.payload = Inner(x, 0)")
#guard outcome (nested "self.payload = Inner(x, 0)") == some (.inr (.finished ["535 3"]))
#guard outcome (nested "self.payload.a = x") == some (.inl (.uninitializedAtExit "self"))
#guard outcome (nested "self.payload.a = self.payload.b") ==
  some (.inl (.uninitializedUse (.field (.field (.var "self") "payload") "b")))

-- Both paths may reach a replacement. D-0003 permits the empty/whole
-- join and rejects the same join when only one field was written.
private def joined (extra : String) : String :=
  "struct Box(Movable):\n" ++
  "    var n: Int\n" ++
  "    var m: Int\n\n" ++
  "    def __init__(out self, n: Int):\n" ++
  "        if n >= 9:\n" ++
  "            self.n = n\n" ++
  "            self.m = self.n + 1\n" ++
  "        else:\n" ++
  "            if n == 5:\n" ++
  "                self.n = n\n" ++ extra ++
  "            return Box(n + 10)\n\n" ++
  "def readBox(p: Box) -> Int:\n" ++
  "    return p.n * 10 + p.m\n\n" ++
  "def main():\n" ++
  "    print(readBox(Box(2)), readBox(Box(5)), readBox(Box(9)))\n"
#guard outcome (joined "                self.m = self.n + 1\n") == some (.inr (.finished ["133 166 100"]))
#guard outcome (joined "") == some (.inl (.partiallyDestroyed "self"))

private def replacements (middle : String) (unreachable := false) : String :=
  "struct Box(Movable):\n" ++
  "    var n: Int\n" ++
  "    var m: Int\n\n" ++
  "    def __init__(out self, n: Int):\n" ++
  "        if n == 1:\n" ++
  "            return Box(n + 1)\n" ++
  (if unreachable then "            self.n = 97\n" else "") ++
  "        self.n = n\n" ++ middle ++
  "        self.m = self.n + 1\n" ++
  "        if n == 4:\n" ++
  (if unreachable then
    "            if n == 4:\n                return Box(self.m)\n" ++
    "            else:\n                return\n            self.n = 99\n"
  else "            return Box(self.m)\n") ++
  "        if n == 6:\n" ++
  "            return Box(n + 1)\n\n" ++
  "def readBox(p: Box) -> Int:\n" ++
  "    return p.n * 10 + p.m\n\n" ++
  "def main():\n" ++
  "    print(readBox(Box(1)), readBox(Box(4)), readBox(Box(6)))\n"
#guard outcome (replacements "" true) == some (.inr (.finished ["23 56 78"]))
#guard outcome (replacements "") == some (.inr (.finished ["23 56 78"]))
#guard outcome (replacements "        if n == 0:\n            return Box(n + 1)\n") ==
  some (.inl (.partiallyDestroyed "self"))

-- The second visit to the loop sees a possible write. With one
-- field the old receiver can end. A second blank field forbids the
-- copy at the top of the next iteration, before any subsequent write.
private def other : Param := ⟨.read, "other", .struct "Box"⟩
private def repeatLoop : Param := ⟨.read, "repeatLoop", .bool⟩
private def replaceNow : Param := ⟨.mutable, "replaceNow", .bool⟩

end MojoGrimoireTest.Soundness.InitializerCall
