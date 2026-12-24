import MojoGrimoire.Driver.Main
import MojoGrimoire.Interp.Run

/-!
Tests of assignments (#1600). Each expected outcome is the compiler's (the
pinned nightly), recorded for the same programs in
`tests/sweep/syntax/assignments_*.cases.json` and `contexts.cases.json`.
-/

namespace MojoGrimoireTest.Parse.Assignment

open MojoGrimoire.Core MojoGrimoire.Parse MojoGrimoire.Check MojoGrimoire.Interp

/-- The program whose `main` has the lines `ls`. -/
private def inMain (ls : List String) : Option Program :=
  (parseSubset ("def main():\n" ++ String.join (ls.map ("    " ++ · ++ "\n")))).toOption

/-- What the program whose `main` has the lines `ls` prints, if it is valid. -/
private def printed (ls : List String) : Option Outcome := do
  let prog ← inMain ls
  guard (checkProgram prog).isOk
  pure (run prog 100000)

/-- The class of the error of the program whose `main` has the lines `ls`. -/
private def rejected (ls : List String) : Option String := do
  match checkProgram (← inMain ls) with
  | .error e => some (MojoGrimoire.Driver.CheckError.className e.error)
  | .ok _ => none

-- A chain stores from the right, each target from the one after it.
#guard printed ["var a = 0", "var b = 0", "var c = 0", "a = b = c = 3", "print(a, b, c)"] ==
  some (.finished ["3 3 3"])
#guard printed ["var a = 1", "_ = a = 3", "print(a)"] == some (.finished ["3"])
#guard printed ["var a: Int", "var b: Int", "a = b = 3", "print(a, b)"] == some (.finished ["3 3"])
#guard printed ["var x = 1", "var a = ref b = x", "b = 7", "print(a, x)"] ==
  some (.finished ["1 7"])
#guard rejected ["var a: Float64 = 0", "var b = 0", "a = b = 3", "print(a, b)"] ==
  some "typeMismatch"
#guard rejected ["var a = var a = 3", "print(a)"] == some "duplicate"
#guard rejected ["var b = 2", "zz = b = 3"] == some "unknownVariable"
#guard printed ["var a = 1", "var b = 2", "var c = (0, 0)", "a, b = c = 5, 6",
    "print(a, b, c[0])"] ==
  some (.finished ["5 6 5"])
#guard printed ["var x = [3]", "ref b = ref c = x", "b[0] = 9", "print(x[0], c[0])"] ==
  some (.finished ["9 9"])

-- A target with an operator gives `None` to the one before it.
#guard printed ["var a: Optional[Int] = 1", "var b = 2", "a = b += 3", "print(a is None, b)"] ==
  some (.finished ["True 5"])
#guard rejected ["var a = 1", "var b = 2", "a = b += 3", "print(a, b)"] == some "typeMismatch"

-- A list that is still used cannot be copied by a chain.
#guard rejected ["var x: List[Int] = [3]", "var y: List[Int] = [1]", "y = x = [5]",
    "print(y[0])"] ==
  some "implicitCopy"
#guard rejected ["var x = [3]", "var b = ref c = x", "print(x[0], c[0])"] == some "implicitCopy"

-- The type after a place must be a type, and the place keeps its own.
#guard printed ["var x = 1", "x: List[Int] = 5", "print(x)"] == some (.finished ["5"])
#guard printed ["var x = 1.0", "x: Int = 2.5", "print(x)"] == some (.finished ["2.5"])
#guard printed ["var x: Optional[Int] = 1", "x: Int = None", "print(x is None)"] ==
  some (.finished ["True"])
#guard printed ["var x: Int8 = 1", "x: Int = 300", "print(x)"] == some (.finished ["44"])
#guard rejected ["var x: Int8 = 1", "var y: Int = 3", "x: Int = y", "print(x)"] ==
  some "typeMismatch"
#guard printed ["var x = 1", "x: String += 5", "print(x)"] == some (.finished ["6"])
#guard rejected ["var x = 1", "x: x = 3"] == some "valueAsType"
#guard rejected ["x: Int", "print(1)"] == some "unknownVariable"
#guard printed ["var x: List[Int] = [1]", "var y = x^", "x: List[Int]", "print(len(y))"] ==
  some (.finished ["1"])

-- A literal, a tuple or a conditional is of that type first.
#guard printed ["var x: List[Int] = [1, 2]", "x: List[Int] = [5]", "print(len(x))"] ==
  some (.finished ["1"])
#guard rejected ["var x: List[Int] = [1]", "x: List[Float64] = [2, 3]", "print(len(x))"] ==
  some "typeMismatch"
#guard rejected ["var x: List[Int] = [1]", "x: Int = [2, 3]", "print(len(x))"] ==
  some "typeMismatch"
#guard rejected ["var x = [1, 2]", "x: List[Int] = [3, 4]", "print(x[0])"] == some "typeMismatch"
#guard rejected ["var x: Int = 1", "x: Float64 = 1 if x == 1 else 2", "print(x)"] ==
  some "typeMismatch"
#guard printed ["var x: Float64 = 0", "var y: Float64 = 0",
    "x, y: Tuple[Float64, Float64] = 5, 6", "print(x, y)"] ==
  some (.finished ["5.0 6.0"])
#guard rejected ["var x = 0", "var y = 0", "x, y: Tuple[Float64, Float64] = 5, 6", "print(x, y)"] ==
  some "typeMismatch"

-- A part of a pattern may have a `var` or a `ref` of its own.
#guard printed ["var x = 1", "x, var y = 3, 4", "(var z, x) = 5, 6", "print(x, y, z)"] ==
  some (.finished ["6 4 5"])
#guard printed ["var x = 1", "var y = 1", "x, (y, var w) = 3, (4, 5)",
    "x, var (p, q) = 3, (4, 5)", "print(x, y, w, p, q)"] ==
  some (.finished ["3 4 5 4 5"])
#guard printed ["var x = 1", "x, var x2 = 3, x", "print(x, x2)"] == some (.finished ["3 1"])
#guard printed ["var z = (1, 2)", "var a, ref b = z", "z[1] = 5", "print(a, b)"] ==
  some (.finished ["1 5"])
#guard printed ["var zs = [(1, 2)]", "for i, var j in zs:", "    j = 5", "    print(i, j)"] ==
  some (.finished ["1 5"])
#guard rejected ["var zs = [(1, 2)]", "for i, var j in zs:", "    i = 5", "    print(i, j)",
    "print(zs[0][0])"] ==
  some "immutablePlace"

-- A `ref` in a pattern only reads, though its tuple can change.
#guard printed ["var z = (1, 2)", "ref a, b = z", "print(a, b)", "z[0] = 5", "print(a)"] ==
  some (.finished ["1 2", "5"])
#guard rejected ["var z = (1, 2)", "ref a, b = z", "a = 8", "print(a, b, z[0], z[1])"] ==
  some "immutablePlace"
#guard rejected ["var z = (1, 2)", "ref a, b = z", "a += 1", "print(z[0])"] == some "immutablePlace"
#guard rejected ["var z = (1, 2)", "var a, ref b = z", "b = 7", "print(a, b, z[1])"] ==
  some "immutablePlace"

-- What names no place cannot be assigned to.
#guard rejected ["5 = 3"] == some "immutablePlace"
#guard rejected ["\"a\" = \"b\""] == some "immutablePlace"
#guard rejected ["var x = 1", "-x = 3"] == some "immutablePlace"
#guard rejected ["5 += 3"] == some "immutablePlace"

end MojoGrimoireTest.Parse.Assignment
