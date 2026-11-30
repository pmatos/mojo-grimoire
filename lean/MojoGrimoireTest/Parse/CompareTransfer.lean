import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run

/-!
Tests of a bare `p^` on an operand of a comparison (#84). The compiler
borrows it where the comparison's method takes the operand by `read` or
`ref`: an array's or a list's comparison, and a struct's method whose
parameter for the operand is `read` or `ref`. It warns that the transfer
has no effect, and `p` stays usable. A struct's method that takes the
operand `var` moves it. Inference makes the borrowed `p^` the place
`transferred p`. The programs are parsed from text, then checked and run.
Each program is written one line per string.
-/

namespace MojoGrimoireTest.Parse.CompareTransfer

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- Parses, checks and runs the program whose lines are `ls`, after the
shared declarations. -/
private def go (ls : List String) : Option Outcome :=
  (parse ("\n".intercalate (decls ++ ls))).toOption.map (run · 100000)
where
  decls := [
    "@fieldwise_init",
    "struct S(Movable):",
    "    var n: Int",
    "    def __lt__(self, other: S) -> Bool:",
    "        return self.n < other.n",
    "    def __ne__(self, var other: S) -> Bool:",
    "        return self.n != other.n",
    "    def __gt__(var self, other: Int) -> Bool:",
    "        return self.n > other",
    "    def __deinit__(deinit self):",
    "        print(\"del\", self.n)"]

-- An array on either side of an order, and a list on either side of `!=`,
-- keep their values.
#guard go ["def main():", "    var a = [1, 2]", "    print(a^ < [1, 3], [1, 3] <= a^)",
  "    var l: List[Int] = [1, 2]", "    print(l^ != [1, 2], [2] != l^)",
  "    print(a[1], len(l))"] == some (.finished ["True False", "False True", "2 2"])

-- In a loop's condition, the borrowed array is there for the next run of
-- the condition (#272).
#guard go ["def main():", "    var ab = [True, False]", "    var t = True",
  "    while ab^ < [True, True] and t:", "        print(1)", "        t = False",
  "    print(\"end\")"] == some (.finished ["1", "end"])

-- So the misfit of the other operand is what the condition reports.
#guard go ["def main():", "    var t = True", "    var b = [2]",
  "    while (b^ != [3] or [1] == [[]]) and t:", "        print(1)", "        t = False"] matches
  some (.rejected ⟨"main", .noMatchingInit _⟩)

-- Both operands may be borrowed transfers of the same array.
#guard go ["def main():", "    var a = [1, 2]", "    print(a^ != a^)", "    print(a[0])"] ==
  some (.finished ["False", "1"])

-- A struct's `read` `self` and `read` `other` borrow; the value dies after
-- its last use, once the comparison is done.
#guard go ["def main():", "    var p = S(1)", "    print(p^ < S(2))", "    print(S(0) < p^)",
  "    print(p.n)"] ==
  some (.finished ["del 2", "True", "del 0", "True", "1", "del 1"])

-- A `var` parameter takes the value: a later use is rejected.
#guard go ["def main():", "    var p = S(1)", "    print(S(0) != p^)", "    print(p.n)"] ==
  some (.rejected ⟨"main", .uninitializedUse (.field (.var "p") "n")⟩)
#guard go ["def main():", "    var p = S(1)", "    print(0 < p^)", "    print(p.n)"] ==
  some (.rejected ⟨"main", .uninitializedUse (.field (.var "p") "n")⟩)

-- The borrowed place must still be one that `p^` could transfer.
#guard go ["def f(l: List[Int]) -> Bool:", "    return l^ != [1]", "def main():",
  "    var l: List[Int] = [1]", "    print(f(l))"] ==
  some (.rejected ⟨"f", .transferFromBorrowed (.var "l")⟩)
#guard go ["def main():", "    var a: List[List[Int]] = [[1], [2]]", "    print(a[0]^ != [1])"] ==
  some (.rejected ⟨"main", .transferFromElement (.index (.var "a") (.int 0))⟩)
#guard go ["def main():", "    var a = [1, 2]", "    var b = a^", "    print(a^ < [1, 3])"] ==
  some (.rejected ⟨"main", .uninitializedUse (.var "a")⟩)

end MojoGrimoireTest.Parse.CompareTransfer
