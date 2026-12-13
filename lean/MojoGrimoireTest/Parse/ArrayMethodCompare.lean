import MojoGrimoire.Parse.Subset
import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run

/-!
Tests of an array's and a list's comparison methods called by name (#236):
`a.__lt__(b)`, `.__le__`, `.__gt__`, `.__ge__`, `.__eq__` and `.__ne__`, on
arrays whose elements are `Int`s, `Bool`s or such arrays, and `xs.__eq__(ys)`
and `xs.__ne__(ys)` on lists. Each is the operator of the same name: it
reads its receiver and its operand by reference, a place once every operand
is evaluated and the receiver last, and a bare `p^` operand borrows `p`
(#84). A literal operand is converted to the receiver's type, and an operand
of another type is a type mismatch; an element type that does not conform is
`violatedConstraint`; a list has no order, so it lacks the four ordering
methods (`unknownAttribute`); a wrong number of arguments is
`arityMismatch`. A receiver that is no place, such as a literal, a call or
`List[u]()`, is outside the subset (#206). Each verdict is the pinned
compiler's for the program, probed on the nightly 1.3.0.dev2026111905.
-/

namespace MojoGrimoireTest.Parse.ArrayMethodCompare

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- The declarations before `main`. -/
private def pre : List String :=
  ["def f():", "    pass",
   "def bump(mut a: Array[Int, 1]) -> Int:", "    a[0] = 0", "    return 0",
   "def grow(mut xs: List[Int]) -> Int:", "    xs.append(1)", "    return 1",
   "@fieldwise_init", "struct H(Movable):", "    var a: Array[Int, 2]"]

/-- Parses and runs the program of `pre` and a `main` whose body is `body`;
a syntax error gives `none`. -/
private def runMain (body : List String) : Option Outcome :=
  match parse ("\n".intercalate (pre ++ "def main():" :: body.map ("    " ++ ·))) with
  | .ok prog => some (run prog 100000)
  | .error _ => none

private def prints (body : List String) (out : List String) : Bool :=
  runMain body == some (.finished out)

private def rejects (body : List String) (e : CheckError) : Bool :=
  runMain body == some (.rejected ⟨"main", e⟩)

-- The six methods of two arrays of `Int`s, of `Bool`s and of arrays.
#guard prints ["var a = [1, 2]", "var b = [1, 3]",
  "print(a.__lt__(b), a.__le__(b), a.__gt__(b), a.__ge__(b), a.__eq__(b), a.__ne__(b))"]
  ["True True False False False True"]
#guard prints ["var a = [1, 2]", "var b = [1, 3]",
  "print(b.__lt__(a), b.__le__(a), b.__gt__(a), b.__ge__(a), b.__eq__(a), b.__ne__(a))"]
  ["False False True True False True"]
#guard prints ["var a = [False, True]", "var b = [True, False]",
  "print(a.__lt__(b), a.__le__(b), a.__gt__(b), a.__ge__(b), a.__eq__(b), a.__ne__(b))"]
  ["True True False False False True"]
#guard prints ["var a = [[1], [2]]", "var b = [[1], [3]]",
  "print(a.__lt__(b), a.__le__(b), a.__gt__(b), a.__ge__(b), a.__eq__(b), a.__ne__(b))"]
  ["True True False False False True"]
#guard prints ["var c = [[True], [False]]", "var d = [[True], [True]]",
  "print(c.__lt__(d), c.__gt__(d), c.__eq__(d))"] ["True False False"]
-- An operand is converted to the receiver's type, as the operator's.
#guard prints ["var a = [1, 2]", "print(a.__lt__([2, 0]), a.__eq__([1, 2]), a.__ge__([0, 9]))"]
  ["True True True"]
#guard prints ["var a = [[1], [2]]", "print(a.__eq__([[1], [2]]), a.__ne__([[1], [9]]))"]
  ["True True"]
#guard prints ["var a = [False, True]", "print(a.__lt__([False, False]), a.__gt__([False, True]))"]
  ["False False"]
-- Both operands are read by reference, the receiver once the operand is
-- evaluated, as the operator does.
#guard prints ["var a = [1]", "print(a.__eq__([bump(a)]))"] ["True"]
#guard prints ["var xs: List[Int] = [1]", "print(xs.__eq__([grow(xs)]), len(xs))"]
  ["False 2"]
-- A bare `p^` operand is borrowed, not moved (#84).
#guard prints ["var a = [1]", "var b = [2]", "print(a.__lt__(b^), len(b))"] ["True 1"]
-- A field of a struct is a place, and a named array is not copied.
#guard prints ["var h = H([1, 2])", "var g = H([1, 3])", "print(h.a.__lt__(g.a), h.a.__ne__(g.a))"]
  ["True True"]
#guard prints ["var p = [1, 2]", "var q = [1, 3]", "print(p.__le__(q), p.__ne__(q), len(p), len(q))"]
  ["True True 2 2"]
-- A list has `__eq__` and `__ne__`, on a value, its elements' types included.
#guard prints ["var xs: List[Int] = [1, 2]", "var ys: List[Int] = [1, 3]",
  "print(xs.__eq__(ys), xs.__ne__(ys), xs.__eq__(xs))"] ["False True True"]
#guard prints ["var xs: List[Int] = [1, 2]",
  "print(xs.__eq__([1, 2]), xs.__ne__([1, 3]), len(xs))"] ["True True 2"]
#guard prints ["var bs: List[Bool] = [True]", "var cs: List[Bool] = [False]",
  "print(bs.__eq__(cs), bs.__ne__(cs))"] ["False True"]
#guard prints ["var xss: List[List[Int]] = [List[Int]()]",
  "var yss: List[List[Int]] = [List[Int]()]", "print(xss.__eq__(yss), xss.__ne__(yss))"]
  ["True False"]

-- Another type, another length, or a literal that does not fit: a type
-- mismatch, before the operands are read.
#guard rejects ["var a = [1]", "print(a.__lt__(1))"]
  (.typeMismatch (.array .int 1) .int)
#guard rejects ["var a = [1]", "var b = [True]", "print(a.__lt__(b))"]
  (.typeMismatch (.array .int 1) (.array .bool 1))
#guard rejects ["var a = [1]", "var b = [1, 2]", "print(a.__eq__(b))"]
  (.typeMismatch (.array .int 1) (.array .int 2))
#guard rejects ["var a = [1]", "print(a.__eq__([1, 2]))"]
  (.typeMismatch (.array .int 1) (.array .int 2))
#guard rejects ["var a = [1]", "print(a.__eq__([]))"] (.typeMismatch (.array .int 1) (.array .int 0))
#guard rejects ["var a: Array[Int, 1]", "var b: Array[Int, 1]", "print(a.__eq__(b))"]
  (.uninitializedUse (.var "a"))
-- An element type that does not conform, before the operands are read.
#guard rejects ["var a = [f()]", "var b = [f()]", "print(a.__eq__(b))"]
  (.violatedConstraint (.array .noneType 1) "__eq__")
#guard rejects ["var a = [f()]", "var b = [f()]", "print(a.__ne__(b))"]
  (.violatedConstraint (.array .noneType 1) "__ne__")
#guard rejects ["var a = [f()]", "var b = [f()]", "print(a.__lt__(b))"]
  (.violatedConstraint (.array .noneType 1) "__lt__")
#guard rejects ["var a: Array[List[Int], 1] = [List[Int]()]",
  "var b: Array[List[Int], 1] = [List[Int]()]", "print(a.__lt__(b))"]
  (.violatedConstraint (.array (.list .int) 1) "__lt__")
-- The mislaid argument is found before the constraint.
#guard rejects ["var a = [f()]", "var b = [1]", "print(a.__eq__(b))"]
  (.typeMismatch (.array .noneType 1) (.array .int 1))
-- A wrong number of arguments is the method's arity.
#guard rejects ["var a = [1]", "print(a.__lt__(a, a))"] (.arityMismatch "__lt__" 1 2)
#guard rejects ["var a = [1]", "print(a.__eq__())"] (.arityMismatch "__eq__" 1 0)
-- A method that the type lacks, with the type's name.
#guard rejects ["var a = [1]", "print(a.__cmp__([2]))"] (.unknownAttribute "Array" "__cmp__")
#guard rejects ["var xs: List[Int] = [1]", "var ys: List[Int] = [2]",
  "print(xs.__lt__(ys))"] (.unknownAttribute "List" "__lt__")
-- A receiver that is no place is outside the subset (#206): the parser
-- rejects a literal, a call of `List[u]()` and a call's result.
#guard runMain ["print([1].__lt__([2]))"] == none
#guard runMain ["print(List[Int]().__eq__(List[Int]()))"] == none
#guard parseSubset ("\n".intercalate (pre ++ ["def main():", "    var a = [1]",
  "    print(len(a).__lt__(1))"])) matches .error (.outside _)

end MojoGrimoireTest.Parse.ArrayMethodCompare
