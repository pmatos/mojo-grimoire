import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Decorators before imports (#1600). The programs are among those of
`tests/sweep/decorator-arguments/` and `tests/parse/import_decorators.cases.json`. `Driver/Files.lean`
has those whose error has a class.
-/

namespace MojoGrimoireTest.Parse.ImportDecorators

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- A program that starts with the lines `ls` and prints the value of `e`. -/
private def program (ls : List String) (e : String := "sqrt(9.0)") : String :=
  "\n".intercalate (ls ++ ["def main():", s!"    print({e})"])

/-- What the program with the lines `ls` prints. -/
private def printed (ls : List String) : Option Outcome :=
  (parseSubset (program ls)).toOption.map (run · 100000)

/-- The line of the syntax error of the program with the lines `ls`. -/
private def errorLine (ls : List String) (e : String := "sqrt(9.0)") : Option Nat :=
  match parseSubset (program ls e) with
  | .error (.syntax e) => some e.line
  | _ => none

-- Two decorators may stand before a `from` import, and say nothing.
#guard printed ["@stable(recursive=True)", "from std.math import sqrt"] == some (.finished ["3.0"])
#guard printed ["@__doc_inline", "from std.math import sqrt"] == some (.finished ["3.0"])
#guard printed ["@__doc_inline", "@stable(recursive=True)", "from std.math import sqrt"] ==
  some (.finished ["3.0"])

-- What is wrong with the import stands on its line, what is wrong with the decorator before it.
#guard errorLine ["@stable(recursive=True)", "from std.math import *"] == some 2
#guard errorLine ["@__doc_inline", "from std.math import sqrt as s"] "s(9.0)" == some 2
#guard errorLine ["@stable(recursive=True)", "import std.math"] "1" == some 2
#guard errorLine ["@stable", "from std.math import sqrt"] == some 1
#guard errorLine ["@stable(since=\"1.0\")", "from std.math import sqrt"] == some 1
#guard errorLine ["@always_inline", "from std.math import sqrt"] == some 1

end MojoGrimoireTest.Parse.ImportDecorators
