import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of a line break in brackets (#1600). Where the line after it is no
deeper than the statement, it may give what is still needed, but not carry on
what is complete, unless a call, a subscript or a signature is open. Each
expected outcome is the compiler's (the pinned nightly): `ex_paren_nl*`,
`nl_*` and `ma_*` in `tests/sweep/syntax/`, and the lines of the errors.
-/

namespace MojoGrimoireTest.Parse.BracketLines

open MojoGrimoire.Core MojoGrimoire.Parse MojoGrimoire.Interp

/-- The program whose `main` has the lines `ls`. -/
private def readBody (ls : List String) : Except ReadError Program :=
  parseSubset ("\n".intercalate ("def main():" :: ls.map ("    " ++ ·)))

/-- What the program whose `main` has the lines `ls` prints. -/
private def printed (ls : List String) : Option Outcome :=
  match readBody ls with
  | .ok prog => some (run prog 100000)
  | .error _ => none

/-- The line of the syntax error of the program whose `main` has the lines
`ls`, counted from the first of them. -/
private def errorLine (ls : List String) : Option Nat :=
  match readBody ls with
  | .error (.syntax e) => some (e.line - 1)
  | _ => none

-- An operator, a call or a string does not carry on the group or the list. The
-- `)` of a group is missing on the line before, and the `]` of a list on the
-- line itself.
#guard errorLine ["var a = (1", "+ 2", ")", "print(a)"] == some 1
#guard errorLine ["var a = [1", "+ 2", "]", "print(a[0])"] == some 2
#guard errorLine ["var a = (1", "if True", "else 2)", "print(a)"] == some 1
#guard errorLine ["var a = (abs(1)", "+ 1)", "print(a)"] == some 1
#guard errorLine ["var a = (abs", "(1))", "print(a)"] == some 1
#guard errorLine ["var a = (\"a\"", "\"b\")", "print(a)"] == some 1
#guard errorLine ["var a = [\"a\"", "\"b\"]", "print(len(a))"] == some 2
-- Neither does an element after a comma.
#guard errorLine ["var a = [1,", "2]", "print(len(a))"] == some 2
#guard errorLine ["var a = (1,", "2)", "print(a[0])"] == some 1
#guard errorLine ["var a = [1,", "2, 3", ", 4", "]", "print(len(a))"] == some 2
-- What is still needed may stand there: an operand, a comma, the end.
#guard printed ["var a = (1 +", "2)", "print(a)"] == some (.finished ["3"])
#guard printed ["var a = [", "1", ", 2", "]", "print(len(a))"] == some (.finished ["2"])
#guard printed ["var t = (1", ", 2", ")", "print(len(t))"] == some (.finished ["2"])
-- A deeper line may carry on.
#guard printed ["var a = (1", "    + 2", "        + 3)", "print(a)"] == some (.finished ["6"])
-- In the brackets of a call or a subscript every line may, in a group within
-- them too.
#guard printed ["print(1", "+ 2", ")"] == some (.finished ["3"])
#guard printed ["print((1", "+ 2))"] == some (.finished ["3"])
#guard printed ["print(abs", "(1))"] == some (.finished ["1"])
#guard printed ["var l = [1, 2, 3, 4]", "print(l[1", "+ 2", "])"] == some (.finished ["4"])
#guard printed ["var a = [abs((1", "+ 1))]", "print(a[0])"] == some (.finished ["2"])
#guard printed ["print(len([1", ", 2]))"] == some (.finished ["2"])

end MojoGrimoireTest.Parse.BracketLines
