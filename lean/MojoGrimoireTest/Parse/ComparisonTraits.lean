import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-! The default methods and requirements of Equatable and Comparable
(#194). Each outcome is the pinned nightly's. -/

namespace MojoGrimoireTest.Parse.ComparisonTraits

open MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

private def outcome (source : List String) : Option Outcome :=
  (parseSubset ("\n".intercalate source)).toOption.map (run · 100000)

private def fields (traits : String) : List String :=
  ["@fieldwise_init", "struct P(" ++ traits ++ "):", "    var x: Int"]

private def compareP (expr : String) : List String :=
  ["def main():", "    var a = P(1)", "    var b = P(2)", "    print(" ++ expr ++ ")"]

private def lt : List String :=
  ["    def __lt__(self, other: Self) -> Bool:", "        print(self.x, other.x)",
   "        return self.x < other.x"]

private def eq : List String :=
  ["    def __eq__(self, other: Self) -> Bool:", "        print(self.x, other.x)",
   "        return self.x == other.x"]

-- Comparable supplies equality too. The reversed comparisons call lt
-- with the other operand first, and a gt override cannot change le.
#guard outcome (fields "Comparable, Movable" ++ lt ++
  compareP "a > b, a.__ge__(b), P.__le__(a, b), a == b, b != a") ==
  some (.finished ["2 1", "1 2", "2 1", "False False True False True"])
#guard outcome (fields "Comparable, Equatable, Movable" ++ lt ++
  ["    def __gt__(self, other: Self) -> Bool:", "        return True"] ++
  compareP "a > b, a <= b") == some (.finished ["2 1", "True True"])

-- The implementation of equality supplies ne only with the trait.
#guard outcome (fields "Equatable, Movable" ++ eq ++ compareP "a != b, P.__ne__(b, b)") ==
  some (.finished ["1 2", "2 2", "True False"])
#guard (outcome (fields "Movable" ++ eq ++ compareP "a != b")).any
  (· matches .rejected ⟨"main", .missingMethod (.struct "P") "__ne__"⟩)
#guard outcome (fields "Equatable, Copyable" ++ compareP "a == b, a != a") ==
  some (.finished ["False False"])

-- A different convention competes with the trait signature on source
-- calls. A variable selects read, a temporary selects var.
#guard outcome (fields "Equatable, Movable" ++
  ["    def __eq__(var self, other: Self) -> Bool:", "        return True"] ++
  compareP "a == b, P(1) == P(2)") == some (.finished ["False True"])

-- A tie for the forward method can still resolve by reflection. A
-- named call has no such alternative.
private def mutableEq : List String := fields "Equatable, Movable" ++
  ["    def __eq__(mut self, other: Self) -> Bool:", "        return False"]

#guard outcome (mutableEq ++ compareP "a == P(1), P(1) == a") ==
  some (.finished ["True True"])
#guard (outcome (mutableEq ++ compareP "a.__eq__(P(1))")).any
  (· matches .rejected ⟨"main", .ambiguousCall "__eq__"⟩)

-- A Boolean result written with out implements the same trait
-- signature. A method missing its other operand keeps the arity error.
#guard outcome (fields "Comparable, Movable" ++
  ["    def __eq__(self, other: Self, out r: Bool):", "        r = True",
   "    def __lt__(self, other: Self, out r: Bool):", "        r = self.x < other.x"] ++
  compareP "a == b, a != b, a < b, a >= b, b > a, b <= a") ==
  some (.finished ["True False True False True False"])
#guard (outcome (fields "Equatable, Movable" ++
  ["    def __eq__(self, out r: Bool):", "        r = True", "def main():", "    print(1)"])).any
  (· matches .rejected ⟨_, .arityMismatch "__eq__" 2 1⟩)
#guard outcome (fields "Equatable, Movable" ++
  ["    def __eq__(self, other: Int, out r: Bool):", "        r = self.x == other"] ++
  compareP "a == b, a != b, a == 1, 1 == a, a.__eq__(1)") ==
  some (.finished ["False True True True True"])

-- A missing requirement is a declaration error, after the source bodies.
#guard outcome (fields "Comparable, Movable" ++ ["def main():", "    print(1)"]) ==
  some (.rejected ⟨"P", .traitConformance "P" "Comparable"⟩)
#guard (outcome (fields "Comparable, Movable" ++ ["def main():", "    print(nope)"])).any
  (· matches .rejected ⟨"main", .unknownVariable "nope"⟩)

private def search (traits method : String) : Option Outcome :=
  outcome (fields traits ++ eq ++ ["def main():", "    var xs: List[P] = [P(1), P(2), P(1)]",
    "    print(xs." ++ method ++ "(P(2)))"])

#guard search "Equatable, Copyable, Movable" "count" ==
  some (.finished ["1 2", "2 2", "1 2", "1"])
#guard search "Equatable, Copyable, Movable" "__contains__" ==
  some (.finished ["1 2", "2 2", "True"])
#guard (search "Copyable, Movable" "count").any (· matches .rejected ⟨"main", .violatedConstraint ..⟩)
#guard (search "Equatable, Movable" "count").any (· matches .rejected ⟨_, .violatedConstraint ..⟩)

private def invalid (body : List String) : Option Outcome :=
  outcome (["@fieldwise_init", "struct Q(Movable):", "    var x: Int", "@fieldwise_init",
    "struct P(Equatable, Movable):", "    var q: Q", "def main():",
    "    var a = P(Q(1))", "    var b = P(Q(2))"] ++ body)

-- No requirement on the fields until an operation needs the default.
#guard invalid ["    if False:", "        print(a == b)", "    print(1)"] == some (.finished ["1"])
#guard (invalid ["    print(a != b)"]).any
  (· matches .rejected ⟨_, .traitConformance "P" "Equatable"⟩)

end MojoGrimoireTest.Parse.ComparisonTraits
