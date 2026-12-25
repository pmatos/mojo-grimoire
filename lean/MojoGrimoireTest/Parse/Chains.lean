import MojoGrimoire.Comptime.Program
import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run
import MojoGrimoire.Print.Source

/-!
Tests of chained comparisons, `a < b < c`, and of `is` on a struct (#1819):
their syntax, the order of what they evaluate, copy and destroy, their
errors, and a chain in a condition that is known before the program runs.
Each expected outcome is the compiler's (the pinned nightly), as
`tests/sweep/chains/` records it.
-/

namespace MojoGrimoireTest.Parse.Chains

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- The declarations before `main`: `T` prints its copies, comparisons and
death. -/
private def pre : List String :=
  ["struct T(ImplicitlyCopyable):", "    var n: Int",
   "    def __init__(out self, n: Int):", "        self.n = n",
   "    def __init__(out self, *, copy: Self):", "        print(\"copy\", copy.n)",
   "        self.n = copy.n",
   "    def __deinit__(deinit self):", "        print(\"del\", self.n)",
   "    def __lt__(self, o: Self) -> Bool:", "        print(\"lt\", self.n, o.n)",
   "        return self.n < o.n",
   "    def __is__(self, o: Self) -> Int:", "        return self.n - o.n",
   "struct R(ImplicitlyCopyable):", "    var n: Int",
   "    def __init__(out self, n: Int):", "        self.n = n",
   "    def __lt__(self, o: Self) -> R:", "        return R(o.n)",
   "    def __gt__(self, o: Self) raises -> Bool:", "        return True",
   "    def __bool__(self) -> Bool:", "        return True",
   "struct V(ImplicitlyCopyable):", "    var n: Int",
   "    def __init__(out self, n: Int):", "        self.n = n",
   "    def __lt__(self, var o: Self) -> Bool:", "        return self.n < o.n",
   "def e(n: Int) -> Int:", "    print(\"e\", n)", "    return n"]

/-- The source of `pre` and a `main` whose body is `body`. -/
private def source (body : List String) : String :=
  "\n".intercalate (pre ++ "def main() raises:" :: body.map ("    " ++ ·)) ++ "\n"

/-- Parses and runs the program of `body`; a syntax error gives `none`. -/
private def runMain (body : List String) : Option Outcome :=
  match parse (source body) with
  | .ok prog => some (run prog 100000)
  | .error _ => none

/-- The error that the checker gives for the program `text`, if any. -/
private def rejected (text : String) : Option CheckError :=
  match parse text with
  | .ok prog => match checkProgram prog with
    | .error r => some r.error
    | .ok () => none
  | .error _ => none

-- Neighbors are compared from the left, up to the first that is false.
#guard runMain ["print(e(1) < e(2) < e(3))"] == some (.finished ["e 1", "e 2", "e 3", "True"])
#guard runMain ["print(e(3) < e(2) < e(1))"] == some (.finished ["e 3", "e 2", "False"])
#guard runMain ["print(e(1) < e(1) + 1 == 2 != 3 >= e(4))"] ==
  some (.finished ["e 1", "e 1", "e 4", "False"])

-- Parentheses end a chain, and `not` binds more loosely on its left.
#guard runMain ["print((1 < 2) == True, not 1 < 2 < 1)"] == some (.finished ["True True"])

-- After an operator `not` takes the comparisons that follow it.
#guard runMain ["print(False == not 1 < 2)"] == some (.finished ["True"])

-- The second operand is copied after the first comparison, a later one is not.
#guard runMain ["var a = T(1)", "var b = T(2)", "var c = T(3)", "print(a < b < c)", "print(a.n, b.n, c.n)"] ==
  some (.finished ["lt 1 2", "copy 2", "lt 2 3", "del 2", "True", "1 2 3", "del 3", "del 2", "del 1"])
#guard runMain ["var a = T(1)", "var b = T(2)", "print(a < b < T(3))"] ==
  some (.finished ["lt 1 2", "del 1", "lt 2 3", "del 3", "del 2", "True"])

-- A comparison that takes its right operand `var` leaves nothing of a value.
#guard runMain ["var a = V(1)", "var b = V(2)", "print(a < b < V(3), b.n)"] == some (.finished ["True 2"])
#guard rejected (source ["print(V(1) < V(2) < V(3))"]) matches some (.uninitializedUse _)
#guard rejected (source ["var b = V(2)", "print(V(1) < b^ < V(3))"]) matches some (.uninitializedUse _)

-- A list literal in the middle is an array for the next comparison.
#guard rejected (source ["var xs: List[Int] = [1]", "print(xs == [1] == xs)"]) matches some (.typeMismatch ..)

-- `is` calls the method, and `is not` another one.
#guard runMain ["print(T(5) is T(3))"] == some (.finished ["del 3", "del 5", "2"])
#guard rejected (source ["print(T(5) is not T(3))"]) matches some (.missingMethod ..)

-- The comparisons give one type, passed by value, and the first may not raise.
#guard rejected (source ["print((R(1) < R(2) < R(3)).n)"]) matches some (.typeMismatch ..)
#guard rejected (source ["print(R(1) > R(2) > R(3))"]) matches some (.typeMismatch ..)
#guard runMain ["print(R(1) > R(2))"] == some (.finished ["True"])

-- A chain of literals is a constant, as each of its comparisons is.
#guard rejected "def f() -> Int:\n    if 1 < 2 < 3:\n        return 1\ndef main():\n    print(f())\n" == none
#guard rejected "def f() -> Int:\n    if 1 < 2 and 2 < 3:\n        return 1\ndef main():\n    print(f())\n" ==
  some (.missingReturn "f")
#guard rejected "def f(n: Int) -> Int:\n    if 1 < 2 < n:\n        return 1\ndef main():\n    print(f(3))\n" ==
  some (.missingReturn "f")

-- A claim is what `and` makes of the comparisons.
#guard joinChains (.call chainCall [.binary .lt (.int 1) (.int 2), .binary .lt (.place (.var chainMiddle)) (.int 3)]) ==
  .binary .and (.binary .lt (.int 1) (.int 2)) (.binary .lt (.int 2) (.int 3))

-- `in` stands in a chain, but `not in` only as its first comparison
-- (`tests/sweep/in-operator/links.cases.json`).
#guard runMain ["print(1 < 2 in [2, 3], 3 < 2 in [2, 3])", "print(1 not in [1, 2] == [1, 2])"] ==
  runMain ["print(True, False)", "print(False)"]
#guard runMain ["print(1 < 3 not in [1, 2])"] == none

end MojoGrimoireTest.Parse.Chains
