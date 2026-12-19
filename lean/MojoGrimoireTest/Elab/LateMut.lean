import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run

/-!
Tests of a subscript read late passed `mut` (#1582): an element of an
`Int`, `n[I]`, or a subscript of a struct that declares `__getitem__` and
`__setitem__`, `s[I]`. Its getter's result is a temporary, which the call
changes; it takes its turn with the plain places, once the subscripts read
late among the other operands are called, and the setter stores it back
once the call is done, after it loads and reads the index again. Each
expected outcome is the compiler's (the pinned nightly), as
`tests/sweep/operand-order/` records it. The programs are parsed from text,
one line per string, after the shared declarations.
-/

namespace MojoGrimoireTest.Elab.LateMut

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- The declarations of the `f_mut_` probes: `bump` and the getter of `R`
change `k`, the getter of `Z` changes `k` and gives 0, and `two_mut` and
`mut_two` print their arguments and add 1 to the one they take `mut`. -/
private def decls : List String := [
  "struct R(Movable):",
  "    var a: Int",
  "    def __init__(out self):",
  "        self.a = 0",
  "    def __getitem__(self, mut k: Int) -> Int:",
  "        k += 1",
  "        print(\"get\", k)",
  "        return k * 10",
  "    def __setitem__(mut self, mut k: Int, v: Int):",
  "        self.a = v",
  "struct Z(Movable):",
  "    var a: Int",
  "    def __init__(out self):",
  "        self.a = 0",
  "    def __getitem__(self, mut k: Int) -> Int:",
  "        k += 1",
  "        print(\"zget\", k)",
  "        return 0",
  "    def __setitem__(mut self, mut k: Int, v: Int):",
  "        self.a = v",
  "struct S(Movable):",
  "    var a: Int",
  "    def __init__(out self):",
  "        self.a = 0",
  "    def __getitem__(self, i: Int) -> Int:",
  "        print(\"sget\", i)",
  "        return self.a",
  "    def __setitem__(mut self, i: Int, v: Int):",
  "        print(\"sset\", i, v)",
  "        self.a = v",
  "def bump(mut k: Int) -> Int:",
  "    k += 1",
  "    print(\"bump\", k)",
  "    return k * 100",
  "def two_mut(mut a: Int, b: Int):",
  "    print(a, b)",
  "    a += 1",
  "def mut_two(a: Int, mut b: Int):",
  "    print(a, b)",
  "    b += 1",
  "def main():",
  "    var k = 1",
  "    var n = 7",
  "    var r = R()",
  "    var z = Z()",
  "    var s = S()"]

/-- Parses and runs the program of the declarations `ds` and the lines `ls`. -/
private def runOf (ds ls : List String) : Option Outcome :=
  (parse ("\n".intercalate (ds ++ ls))).toOption.map (run · 100000)

private def inInt (ls : List String) : Option Outcome :=
  runOf decls (ls ++ ["    print(n)", "    print(\"k\", k)"])

private def inStruct (ls : List String) : Option Outcome :=
  runOf decls (ls ++ ["    print(s.a)", "    print(\"k\", k)"])

-- An element of an `Int` passed `mut` reads its index after the calls and
-- the getters of the other operands, and again to store the temporary back.
#guard inInt ["    two_mut(n[z[k]], bump(k))"] ==
  some (.finished ["bump 2", "zget 3", "7 200", "zget 4", "8", "k 4"])
#guard inInt ["    two_mut(n[z[k]], r[k])"] ==
  some (.finished ["get 2", "zget 3", "7 20", "zget 4", "8", "k 4"])
#guard inInt ["    mut_two(r[k], n[z[k]])"] ==
  some (.finished ["get 2", "zget 3", "20 7", "zget 4", "8", "k 4"])
#guard inInt ["    mut_two(bump(k), n[z[k]])"] ==
  some (.finished ["bump 2", "zget 3", "200 7", "zget 4", "8", "k 4"])

-- It takes its turn with the plain places, in operand order.
#guard inInt ["    two_mut(n[z[k]], k)"] ==
  some (.finished ["zget 2", "7 2", "zget 3", "8", "k 3"])
#guard inInt ["    mut_two(k, n[z[k]])"] ==
  some (.finished ["zget 2", "1 7", "zget 3", "8", "k 3"])

-- A subscript of a struct passed `mut` does the same through its getter
-- and its setter.
#guard inStruct ["    two_mut(s[z[k]], r[k])"] ==
  some (.finished ["get 2", "zget 3", "sget 0", "0 20", "zget 4", "sset 0 1", "1", "k 4"])
#guard inStruct ["    mut_two(bump(k), s[z[k]])"] ==
  some (.finished ["bump 2", "zget 3", "sget 0", "200 0", "zget 4", "sset 0 1", "1", "k 4"])

-- A store into an element of an element of an `Int` goes through the same
-- temporary: the getter of `z` runs after the value's call, and again to
-- store the temporary back.
#guard inInt ["    n[z[k]][0] = bump(k)"] ==
  some (.finished ["bump 2", "zget 3", "zget 4", "200", "k 4"])
#guard inInt ["    n[z[k]][0] += bump(k)"] ==
  some (.finished ["bump 2", "zget 3", "zget 4", "zget 5", "207", "k 5"])

-- A reference in its index that a later operand invalidates is rejected.
#guard (runOf [] ["def two_mut(mut a: Int, b: Int):", "    a += b",
    "def grow(mut xs: List[Int]) -> Int:", "    xs.append(0)", "    xs.append(0)",
    "    return 5", "def main():", "    var n = 7", "    var xs: List[Int] = [0]",
    "    two_mut(n[xs[0]], grow(xs))", "    print(n)"]).any
  (· matches .rejected ⟨_, .invalidatedReference _⟩)

end MojoGrimoireTest.Elab.LateMut
