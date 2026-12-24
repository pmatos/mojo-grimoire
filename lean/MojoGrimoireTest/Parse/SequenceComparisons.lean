import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Comparisons of lists and arrays whose elements have operators of their own
(#1891): `!=` of the elements in order for `==`, `<` twice for the order of arrays,
and no question at all for a list and itself. The programs are among those of
`tests/sweep/sequence-comparisons/`.
-/

namespace MojoGrimoireTest.Parse.SequenceComparisons

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- `S` has `==` and `<`, which print, and `Z` no operator. -/
private def declarations : List String :=
  ["@fieldwise_init", "struct S(Comparable, Copyable):", "    var n: Int",
   "    def __eq__(self, o: Self) -> Bool:", "        print(\"eq\", self.n, o.n)", "        return self.n == o.n",
   "    def __lt__(self, o: Self) -> Bool:", "        print(\"lt\", self.n, o.n)", "        return self.n < o.n",
   "@fieldwise_init", "struct Z(Copyable):", "    var n: Int"]

/-- The outcome of `main` with the lines `body`, after the declarations. -/
private def outcome (body : List String) : Option Outcome :=
  (parseSubset ("\n".intercalate (declarations ++ "def main():" :: body.map ("    " ++ ·)))).toOption.map (run · 100000)

#guard outcome ["var x: List[S] = [S(1), S(2)]", "var y: List[S] = [S(1), S(3)]", "print(x == y)"] ==
  some (.finished ["eq 1 1", "eq 2 3", "False"])
#guard outcome ["var x: List[S] = [S(1), S(2)]", "print(x == x)"] == some (.finished ["True"])
#guard outcome ["var x: Array[S, 1] = [S(1)]", "print(x != x)"] == some (.finished ["eq 1 1", "False"])
#guard outcome ["var x: Array[S, 1] = [S(1)]", "print(x >= x)"] == some (.finished ["lt 1 1", "lt 1 1", "True"])
#guard outcome ["var x: List[S] = [S(1)]", "print([S(2)] == x)"] == some (.finished ["eq 1 2", "False"])
#guard outcome ["var x = List[Z]()", "print(x == x)"] matches some (.rejected ⟨_, .violatedConstraint ..⟩)
#guard outcome ["var x = List[Z]()", "print(x == [])"] matches some (.rejected ⟨_, .violatedConstraint ..⟩)
#guard outcome ["var x = List[Z]()", "print(x != [Z(1)])"] matches some (.rejected ⟨_, .violatedConstraint ..⟩)

end MojoGrimoireTest.Parse.SequenceComparisons
