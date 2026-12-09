import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
An expression statement whose expression is a call that returns a reference
destroys nothing of its own (#379): the reference belongs to the value it
points into, and only that value's owner destroys it. A call that returns a
value still destroys it at the statement. The programs below are the ones
recorded from the compiler in
`tests/conformance/ownership/expr_reference_*.mojo`.
-/

namespace MojoGrimoireTest.Interp.ExprRef

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab MojoGrimoire.Parse
open MojoGrimoire.Interp

/-- The result of running the program whose lines are `ls`, if it parses. -/
private def outcome (ls : List String) : Option Outcome :=
  (parseSubset ("\n".intercalate ls)).toOption.map (run · 100000 maxDepth)

private def p : List String := [
  "struct P(ImplicitlyCopyable):",
  "    var v: Int",
  "",
  "    def __init__(out self, v: Int):",
  "        self.v = v",
  "        print(\"mk\", v)",
  "",
  "    def __deinit__(deinit self):",
  "        print(\"drop\", self.v)",
  "",
  ""]

private def pMethod : List String := [
  "struct P(ImplicitlyCopyable):",
  "    var v: Int",
  "",
  "    def __init__(out self, v: Int):",
  "        self.v = v",
  "        print(\"mk\", v)",
  "",
  "    def __deinit__(deinit self):",
  "        print(\"drop\", self.v)",
  "",
  "    def same(ref self) -> ref [self] Self:",
  "        return self",
  "",
  ""]

private def sameAndMk : List String := [
  "def same(ref x: P) -> ref [x] P:",
  "    return x",
  "",
  "def mk(v: Int) -> P:",
  "    return P(v)",
  "",
  ""]

-- A reference into a variable is not destroyed at the statement; the
-- variable dies at its last use, and the argument temporary once.
#guard outcome (p ++ sameAndMk ++ [
  "def main():",
  "    var a = mk(1)",
  "    same(a)",
  "    print(\"x\")",
  "    same(mk(2))",
  "    print(\"y\")"]) ==
  some (.finished ["mk 1", "drop 1", "x", "mk 2", "drop 2", "y"])

-- A method that returns a reference destroys nothing at the statement.
#guard outcome (pMethod ++ [
  "def mk(v: Int) -> P:",
  "    return P(v)",
  "",
  "def main():",
  "    var a = mk(1)",
  "    a.same()",
  "    print(\"x\")",
  "    print(a.v)"]) ==
  some (.finished ["mk 1", "x", "1", "drop 1"])

-- A reference into a list element is not destroyed at the statement, and
-- the list destroys its element once, at the end.
#guard outcome (p ++ [
  "def same(ref x: P) -> ref [x] P:",
  "    return x",
  "",
  "def main():",
  "    var xs = List[P]()",
  "    xs.append(P(10))",
  "    same(xs[0])",
  "    print(\"x\")",
  "    print(xs[0].v)"]) ==
  some (.finished ["mk 10", "x", "10", "drop 10"])

-- A call that returns a reference into an array element destroys nothing
-- there either.
#guard outcome (p ++ [
  "def at(ref a: Array[P, 2]) -> ref [a] P:",
  "    return a[0]",
  "",
  "def main():",
  "    var arr = [P(1), P(2)]",
  "    at(arr)",
  "    print(\"x\")",
  "    print(arr[0].v)"]) ==
  some (.finished ["mk 1", "mk 2", "x", "1", "drop 1", "drop 2"])

-- Nested calls all return the same reference, and none is destroyed.
#guard outcome (p ++ sameAndMk ++ [
  "def main():",
  "    var a = mk(1)",
  "    same(same(a))",
  "    print(\"x\")",
  "    print(a.v)"]) ==
  some (.finished ["mk 1", "x", "1", "drop 1"])

end MojoGrimoireTest.Interp.ExprRef
