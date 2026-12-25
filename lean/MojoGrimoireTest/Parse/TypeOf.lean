import MojoGrimoire.Driver.Main
import MojoGrimoire.Interp.Run

/-!
Tests of `type_of` and of the smaller forms of expressions (#1600). Each expected
outcome is the compiler's (the pinned nightly), recorded for the same programs in
`tests/sweep/syntax/type_of.cases.json` and `assignments_*.cases.json`.
-/

namespace MojoGrimoireTest.Parse.TypeOf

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
  match parseSubset ("def main():\n" ++ String.join (ls.map ("    " ++ · ++ "\n"))) with
  -- Compile-time code, `type_of` too, is checked before inference.
  | .error (.rejected e) => some (MojoGrimoire.Driver.CheckError.className e.error)
  | .error _ => none
  | .ok prog => match checkProgram prog with
    | .error e => some (MojoGrimoire.Driver.CheckError.className e.error)
    | .ok _ => none

-- The type of an expression, with the variables in scope where it stands.
#guard printed ["for i in range(2):", "    var y: type_of(i) = i", "    print(y)"] ==
  some (.finished ["0", "1"])
#guard printed ["var x = [1, 2]", "var y: type_of(x) = [3, 4]", "var z: type_of(x[0]) = 5",
    "print(y[1], z)"] ==
  some (.finished ["4 5"])
#guard printed ["var x = 5", "var y: type_of(x)", "y = 8", "print(y)"] == some (.finished ["8"])
#guard printed ["var x = 1.5", "var y: type_of(x > 1) = True", "print(y)"] ==
  some (.finished ["True"])
#guard rejected ["var x = 5", "var y: type_of(nosuch) = 1"] == some "unknownVariable"
#guard rejected ["var x = 5", "var y: type_of(y) = 1"] == some "unknownVariable"

-- `not` starts any operand.
#guard printed ["print(True == not False)"] == some (.finished ["True"])
#guard printed ["var x = True", "print(x and not x or not x, not not x, x == not x == False)"] ==
  some (.finished ["False True True"])
#guard rejected ["print(1 + not True)"] == some "noMatchingMethod"
#guard printed ["print(not 1 < 2, 3 * -1, - - 1, not not not 1)"] ==
  some (.finished ["False -3 1 False"])

-- A literal has elements and methods, and parentheses keep a place a place.
#guard printed ["print([1, 2][1], [[1], [2]][1][0], (1, 2)[1])"] == some (.finished ["2 2 2"])
#guard printed ["var i = 1", "print([1, 2][i])"] == some (.finished ["2"])
#guard printed ["print([1, 2].__len__(), len([3]))"] == some (.finished ["2 1"])
#guard printed ["var x = 1", "(x) = 3", "((x)) = 4", "print(x)"] == some (.finished ["4"])

-- Repeated transfers, and one of an operator's result.
#guard printed ["var a: List[Int] = [1]", "var b = a^^", "print(len(b))"] == some (.finished ["1"])
#guard printed ["var a = 1", "var b = (a + 1)^", "print(b)"] == some (.finished ["2"])
#guard printed ["var a = 3", "print(a^ + 2, a ^ -1, a ^ ~1)"] == some (.finished ["1 -4 -3"])

-- Parentheses group a type, and a comma may follow the argument of `List`.
#guard printed ["var xs: List[(Int)] = [1]", "print(xs[0])"] == some (.finished ["1"])
#guard rejected ["var x: (Int,) = (1,)", "print(x[0])"] == some "valueAsType"
#guard printed ["var x: List[Int,] = [1]", "var y: List[List[Int,],] = [[1]]",
    "print(len(x), len(y))", "var z = List[Int,]()", "print(len(z))"] ==
  some (.finished ["1 1", "0"])

-- `var x` in a value declares a variable that nothing gives a type.
#guard rejected ["print(1 + var x)"] == some "invalidType"
#guard rejected ["var x = 1", "print(var x)"] == some "invalidType"

end MojoGrimoireTest.Parse.TypeOf
