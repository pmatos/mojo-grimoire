import MojoGrimoire.Driver.Main

/-!
Tests of static tuples, lists of indices and the constructors of an array
(#2060): how one is made, read, changed, compared and printed, and what is
rejected. Each expected outcome is the compiler's (the pinned nightly), as
`tests/sweep/fixed-arrays/` records it.
-/

namespace MojoGrimoireTest.Parse.StaticTuples

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- The program of the declarations `pre` and a `main` whose body is `body`. -/
private def program (body pre : List String) : Except SyntaxError Program :=
  parse ("\n".intercalate ("from std.utils import Index, IndexList, StaticTuple" :: pre ++
    "def main() raises:" :: body.map ("    " ++ ·)))

/-- Runs the program of `body` after `pre`; a syntax error gives `none`. -/
private def runMain (body : List String) (pre : List String := []) : Option Outcome :=
  match program body pre with
  | .ok prog => some (run prog 100000)
  | .error _ => none

/-- The error that the checker gives for the program of `body`. -/
private def rejection (body : List String) : Option CheckError :=
  match program body [] with
  | .ok prog => match checkProgram prog with
    | .error r => some r.error
    | .ok () => none
  | .error _ => none

-- The elements are given one by one, or one value for all of them.
#guard runMain ["var t = StaticTuple[Int, 3](1, 2, 3)", "print(t, t[1], len(t), t.size)", "print(StaticTuple[Int, 2](7))",
    "print(StaticTuple[Float64, 2](fill=1.5))"] ==
  some (.finished ["(1, 2, 3) 2 3 3", "(7, 7)", "(1.5, 1.5)"])

-- An element is read as a copy and stored; a copy of the tuple is another.
#guard runMain ["var t = StaticTuple[Int, 3](1, 2, 3)", "var u = t", "t[1] = 9", "t[0] += 4", "print(t, u, t.get[1]())"] ==
  some (.finished ["(5, 9, 3) (1, 2, 3) 9"])

-- `repr` names the type; static tuples are compared in order.
#guard runMain ["var t = StaticTuple[Int, 2](1, 5)", "var u = StaticTuple[Int, 2](3, 4)", "print(repr(t), t == u, t < u)"] ==
  some (.finished ["StaticTuple[SIMD[DType.int, 1], 2](Int(1), Int(5)) False True"])

-- The number of elements may be a parameter, which the argument gives.
#guard (parseSubset "from std.utils import IndexList, StaticTuple
def first[n: Int](t: StaticTuple[Int, n]) -> Int:
    return t[0] * n
def last[n: Int](i: IndexList[n]) -> Int:
    return i[n - 1]
def main():
    print(first(StaticTuple[Int, 3](4, 2, 3)), last(IndexList[2](5, 6)))
").toOption.map (run · 100000) == some (.finished ["12 6"])

-- A list of indices has operators, and an order that holds at every place.
#guard runMain ["var a = Index(1, 5)", "var b = Index(3, 5)", "print(a + b, b - a, a < b, a <= b, a == b)",
    "print(Index(4), repr(a), a.flattened_length(), a.reverse())"] ==
  some (.finished ["(4, 10) (2, 0) False True False", "(4,) IndexList[2, int64]((1, 5)) 5 (5, 1)"])

-- It is made from a literal and from a tuple, and is zero without a value.
#guard runMain ["var a: IndexList[3] = [1, 2, 3]", "var b: IndexList[3] = (4, 5, 6)", "print(a, b, IndexList[2](), IndexList[2](7))"] ==
  some (.finished ["(1, 2, 3) (4, 5, 6) (0, 0) (7, 7)"])

-- An array has its elements built in place, by their type or by a function.
#guard runMain ["var a = Array[Int, 3]()", "var b = Array[Int, 3](fill_with=square)", "var c = Array[Optional[Int], 2](fill=None)",
    "print(a, b, c[0] is None)"] ["def square(i: Int) -> Int:", "    return i * i"] ==
  some (.finished ["[0, 0, 0] [0, 1, 4] True"])

-- A static tuple needs its types, and converts nothing to itself.
#guard (rejection ["var t = StaticTuple(1, 2, 3)"]) matches some (.noMatchingInit ..)
#guard (rejection ["var t = StaticTuple[Int, 3](value=1)"]) matches some (.noMatchingInit ..)
#guard (rejection ["var i = Index(4, 5)", "print(i + 1)"]) matches some (.typeMismatch ..)
#guard (rejection ["var i: IndexList[2] = (1, 2, 3)", "print(i)"]) matches some (.violatedConstraint ..)

end MojoGrimoireTest.Parse.StaticTuples
