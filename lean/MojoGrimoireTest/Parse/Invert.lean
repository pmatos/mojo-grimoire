import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run

/-! Direct unary inversion and the type of its result (#978). -/

namespace MojoGrimoireTest.Parse.Invert

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

private def runMain (body : List String) : Option Outcome :=
  let lines := ["def fb(a: Bool):", "    print(a)", "def main():"] ++ body.map ("    " ++ ·)
  (parse ("\n".intercalate lines)).toOption.map (run · 100000)

-- Prefixes associate to the right, inside multiplication but outside
-- indexing and transfer. Inversion borrows a transferred operand.
#guard runMain ["var x = 1", "print(-~x, ~-x, ~~x, ~x*2, x*~x, ~x-1, ~(x-1))"] ==
  some (.finished ["2 0 1 -4 -2 -3 -1"])
#guard runMain ["var xs: List[Int] = [1, 2]", "print(~xs[1], xs[~-1])"] ==
  some (.finished ["-3 1"])
#guard runMain ["var x = 1", "print(~x^)", "print(x, ~True, not ~x)"] ==
  some (.finished ["-2", "1 False False"])

-- Exact until a concrete Int is required.
#guard runMain ["print(~9223372036854775808 < 0, ~(9223372036854775807 + 1) < 0)",
    "var x = ~9223372036854775808", "print(x < 0)"] ==
  some (.finished ["True True", "False"])
#guard runMain ["print(~9223372036854775807 - 1 < 0)"] == some (.finished ["True"])

-- A literal expression and a variable select different rejection classes.
#guard runMain ["var x = 1", "fb([~x])"] matches some (.rejected ⟨"main", .typeMismatch ..⟩)
#guard runMain ["fb([~1])"] matches some (.rejected ⟨"main", .noMatchingInit _⟩)
#guard runMain ["var xs: List[Int] = [1, 2]", "print(xs[~0])"] matches
  some (.rejected ⟨"main", .negativeIndex _⟩)
#guard runMain ["var xs: List[Int] = [1]", "print(~xs)"] ==
  some (.rejected ⟨"main", .missingMethod (.list .int) "__invert__"⟩)
#guard runMain ["var x: Int", "print(~x)"] ==
  some (.rejected ⟨"main", .uninitializedUse (.var "x")⟩)

-- An expression statement beginning with a prefix reads the whole sum.
#guard runMain ["var x = 1", "~x + 2", "print(x)"] == some (.finished ["1"])

-- Inverting a struct calls its method. Inverting its test instead still
-- uses the result type of __bool__, including inside mixed connectives.
#guard (parse ("\n".intercalate [
    "@fieldwise_init", "struct S:", "    var n: Int",
    "    def __bool__(self) -> Int:", "        return self.n",
    "    def __invert__(self) -> Bool:", "        return self.n == 4",
    "def main():", "    var s = S(4)",
    "    print(~s, not s, (not s) and ~s, (~s) or (not s))"])).toOption.map (run · 100000) ==
  some (.finished ["True -5 True True"])

end MojoGrimoireTest.Parse.Invert
