import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run
import MojoGrimoire.Print.Source

/-!
Tests of the `else` block of a loop and of a loop that assigns to a place
(#1819): when the block runs, where a `break` or a `continue` in it goes, its
scope, the values that die and the variables that are initialized on each side,
and what is printed back. Each expected outcome is the compiler's (the pinned
nightly), as `tests/sweep/loop-else/` records it.
-/

namespace MojoGrimoireTest.Parse.LoopElse

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- The declarations before `main`: `T` prints its death. -/
private def pre : List String :=
  ["struct T(ImplicitlyCopyable):", "    var n: Int",
   "    def __init__(out self, n: Int):", "        self.n = n",
   "    def __deinit__(deinit self):", "        print(\"del\", self.n)",
   "def e(n: Int) -> Int:", "    print(\"e\", n)", "    return n",
   "def leave(b: Bool):", "    var t = T(1)", "    for i in range(2):", "        if b:",
   "            break", "    else:", "        print(\"e\")", "        print(t.n)", "        return",
   "    print(\"after\")",
   "struct Q:", "    var t: T", "    def __init__(out self):", "        self.t = T(5)",
   "    def __getitem__(self, i: Int) -> T:", "        print(\"get\", i)", "        return self.t",
   "    def __setitem__(mut self, i: Int, v: T):", "        print(\"set\", i, v.n)"]

/-- The source of `pre` and a `main` whose body is `body`. -/
private def source (body : List String) : String :=
  "\n".intercalate (pre ++ "def main():" :: body.map ("    " ++ ·)) ++ "\n"

/-- Parses and runs the program of `body`; a syntax error gives `none`. -/
private def runMain (body : List String) : Option Outcome :=
  match parse (source body) with
  | .ok prog => some (run prog 100000)
  | .error _ => none

/-- The error that the checker gives for the program of `body`, if any. -/
private def rejected (body : List String) : Option CheckError :=
  match parse (source body) with
  | .ok prog => match checkProgram prog with
    | .error r => some r.error
    | .ok () => none
  | .error _ => none

/-- Whether the program of `body` is the same once printed and read again. -/
private def printsBack (body : List String) : Bool :=
  match parseRaw (source body) with
  | .ok prog => match parseRaw prog.print with
    | .ok again => again.print == prog.print
    | .error _ => false
  | .error _ => false

-- The block runs when the condition is false, and not after a `break`.
#guard runMain ["var i = 0", "while i < 2:", "    i += 1", "else:", "    print(\"e\", i)",
    "for j in range(3):", "    if j == 1:", "        break", "else:", "    print(\"no\")", "print(i)"] ==
  some (.finished ["e 2", "2"])

-- A jump in the block belongs to the loop around it.
#guard runMain ["for i in range(3):", "    for j in range(1):", "        if j == 5:", "            break",
    "    else:", "        if i == 1:", "            break", "        print(\"c\", i)", "        continue",
    "    print(\"no\")", "print(\"end\")"] == some (.finished ["c 0", "end"])
#guard rejected ["while False:", "    pass", "else:", "    break"] == some (.notInLoop "break")

-- Each side of the loop has its own path, on which values die.
#guard runMain ["leave(True)", "leave(False)"] ==
  some (.finished ["del 1", "after", "e", "1", "del 1"])

-- The block initializes a variable only where no `break` goes past it.
#guard runMain ["var t: Int", "for i in range(2):", "    pass", "else:", "    t = 4", "print(t)"] ==
  some (.finished ["4"])
#guard rejected ["var t: Int", "for i in range(2):", "    if i == 1:", "        break", "else:",
    "    t = 4", "print(t)"] == some (.uninitializedUse (.var "t"))

-- The block sees no name of the loop.
#guard rejected ["for i in range(2):", "    var x = 1", "else:", "    print(x)"] == some (.unknownVariable "x")
#guard rejected ["for i in range(2):", "    pass", "else:", "    print(i)"] == some (.unknownVariable "i")

-- A loop can assign each value to a place, which keeps the last one.
#guard runMain ["var xs: List[Int] = [5, 6]", "for xs[0] in range(3):", "    print(xs[0])",
    "print(xs[0], xs[1])", "var t = T(9)", "for t.n in range(2):", "    pass", "else:",
    "    print(\"e\", t.n)"] == some (.finished ["0", "1", "2", "2 6", "e 1", "del 1"])

-- A place that a call finds is found in each round: before a range is asked for a
-- value, so once more at the end, and after a list in a place gives an element.
#guard runMain ["var xs: List[Int] = [5, 6]", "for xs[e(1)] in range(2):", "    print(xs[1])", "else:",
    "    print(\"else\")"] == some (.finished ["e 1", "0", "e 1", "1", "e 1", "else"])
#guard runMain ["var xs: List[Int] = [5, 6]", "var ys: List[Int] = [7, 8]", "for xs[e(1)] in ys:", "    print(xs[1])"] ==
  some (.finished ["e 1", "7", "e 1", "8"])
#guard runMain ["var xs: List[Int] = [5, 6]", "for xs[e(1)] in range(5):", "    if xs[1] == 1:", "        break",
    "    continue"] == some (.finished ["e 1", "e 1"])

-- Of a place that a setter stores back, only the index runs before the loop goes on.
#guard runMain ["var q = Q()", "for q[e(1)].n in range(1):", "    pass", "print(\"x\")"] ==
  some (.finished ["e 1", "get 1", "set 1 0", "del 0", "e 1", "del 5", "x"])

-- The places of several targets are all found first, once more than there are values.
#guard runMain ["var xs: List[Int] = [5, 6]", "for xs[e(1)], k in [(1, 2)]:", "    print(xs[1], k)"] ==
  some (.finished ["e 1", "1 2", "e 1"])
#guard runMain ["var xs: List[Int] = [5, 6]", "var ys = [(1, 2)]", "for xs[e(1)], xs[e(0)] in ys:", "    print(xs[1])"] ==
  some (.finished ["e 1", "e 0", "1"])

-- A value is no place that a loop can assign to.
#guard rejected ["for e(1) in range(2):", "    pass"] matches some (.immutablePlace _)
#guard rejected ["for 3 in range(2):", "    pass"] matches some (.immutablePlace _)
#guard rejected ["for True in range(2):", "    pass"] matches some (.immutablePlace _)

-- A `break` alone leaves `while True`, so an old value that it replaces dies before.
#guard runMain ["var t = T(1)", "print(\"a\")", "while True:", "    t = T(2)", "    break", "print(t.n)"] ==
  some (.finished ["del 1", "a", "2", "del 2"])

-- An `else` block is printed after its loop, also where it stands alone in another one.
#guard printsBack ["var i = 0", "while i < 2:", "    i += 1", "else:", "    for j in range(1):",
    "        pass", "    else:", "        print(i)", "var xs = [1]", "for xs[0] in range(2):", "    pass", "for xs[e(0)] in range(2):", "    pass"]

end MojoGrimoireTest.Parse.LoopElse
