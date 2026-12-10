import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
An expression statement that is a place only locates it (#400): it copies
nothing, `p^` there moves nothing, and a bare variable or a field of one
need not be initialized. It is no use for the value, which dies at its
previous last use. The programs below are the ones recorded from the
compiler in `tests/conformance/ownership/expr_place_*.mojo`.
-/

namespace MojoGrimoireTest.Interp.ExprPlace

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab MojoGrimoire.Parse
open MojoGrimoire.Interp

/-- The result of running the program whose lines are `ls`, if it parses. -/
private def outcome (ls : List String) : Option Outcome :=
  (parseSubset ("\n".intercalate ls)).toOption.map (run · 100000 maxDepth)

private def movable : List String := [
  "struct M(Movable):",
  "    var n: Int",
  "",
  "    def __init__(out self, n: Int):",
  "        self.n = n",
  "",
  "    def __deinit__(deinit self):",
  "        print(\"del M\", self.n)",
  "",
  ""]

private def copyable : List String := [
  "struct T(ImplicitlyCopyable):",
  "    var n: Int",
  "",
  "    def __init__(out self, n: Int):",
  "        self.n = n",
  "",
  "    def __deinit__(deinit self):",
  "        print(\"del T\", self.n)",
  "",
  ""]

-- A place is read, not copied, and the value dies after its last use.
#guard outcome (movable ++ [
  "def main():",
  "    var a = M(1)",
  "    a",
  "    print(\"mid\")",
  "    print(a.n)"]) == some (.finished ["mid", "1", "del M 1"])

-- A value whose only appearance is a place statement dies at its declaration.
#guard outcome (movable ++ [
  "def main():",
  "    var a = M(1)",
  "    a",
  "    print(\"mid\")"]) == some (.finished ["del M 1", "mid"])

-- A copyable place is not copied either: no copy is made and destroyed.
#guard outcome (copyable ++ [
  "def main():",
  "    var a = T(1)",
  "    a",
  "    print(\"mid\")",
  "    print(a.n)"]) == some (.finished ["mid", "1", "del T 1"])

-- `p^` on a line of its own moves nothing.
#guard outcome (movable ++ [
  "def main():",
  "    var a = M(1)",
  "    a^",
  "    print(a.n)"]) == some (.finished ["1", "del M 1"])

end MojoGrimoireTest.Interp.ExprPlace
