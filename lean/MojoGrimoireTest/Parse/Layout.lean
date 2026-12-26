import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of the lines and blocks of a file (#1600). Each expected outcome and
line is the compiler's (the pinned nightly), recorded for the same shapes in
`tests/parse/syntax_7.cases.json` and `tests/sweep/syntax/`. Lines in brackets
are in `BracketLines.lean`.
-/

namespace MojoGrimoireTest.Parse.Layout

open MojoGrimoire.Core MojoGrimoire.Parse MojoGrimoire.Interp

/-- What the program with the lines `ls` prints. -/
private def printed (ls : List String) : Option Outcome :=
  match parseSubset ("\n".intercalate ls) with
  | .ok prog => some (run prog 100000)
  | .error _ => none

/-- The line of the syntax error of the program with the lines `ls`. -/
private def errorLine (ls : List String) : Option Nat :=
  match parseSubset ("\n".intercalate ls) with
  | .error (.syntax e) => some e.line
  | _ => none

private def main1 : List String := ["def main():", "    print(1)"]

-- A `...` is a statement of its own: nothing stands after it.
#guard errorLine ["def main():", "    ... print(1)"] == some 2
#guard errorLine ["def main():", "    ... var x = 1", "    print(1)"] == some 2
-- A store takes one operator.
#guard errorLine ["def main():", "    var xs = [1, 2]", "    xs[0:1] = += xs[1:2]"] == some 3

-- What is missing may stand on a line that is no deeper than the statement, but
-- inside the function, and what goes on with a complete statement on a deeper one.
#guard printed ["def main():", "    var a = 1 +", "    2", "    print(a)"] == some (.finished ["3"])
#guard printed ["def main():", "    var a = 1 +", " 2", "    print(a)"] == some (.finished ["3"])
#guard errorLine ["def main():", "    var a = 1 +", "2", "    print(a)"] == some 3
#guard printed ["def main():", "    var a = 1", "        + 2", "    print(a)"] == some (.finished ["3"])
#guard errorLine ["def main():", "    var a = 1", "    = 2"] == some 3

-- A file, a function and a field may have a docstring at another column.
#guard printed (["\"\"\"Doc.\"\"\""] ++ main1) == some (.finished ["1"])
#guard printed (["  \"\"\"Doc.\"\"\"", ""] ++ main1) == some (.finished ["1"])
#guard printed ["def main():", "        \"\"\"Doc.\"\"\"", "    print(1)"] == some (.finished ["1"])
#guard printed (["struct S:", "    var x: Int", "  \"\"\"Doc.\"\"\""] ++ main1) == some (.finished ["1"])
#guard errorLine (["\"\"\"Doc.\"\"\"", "\"\"\"Doc.\"\"\""] ++ main1) == some 2

-- An empty body is an error at its header, whatever follows.
#guard errorLine ["def main():", "    if True:", "    var x = 1", "        print(x)"] == some 2
-- A column between those of two blocks belongs to neither.
#guard errorLine ["def main():", "    if True:", "        print(1)", "      print(2)"] == some 4

-- Each case of a `match` may stand less deep than the one before it, down to the `match`, and
-- none deeper. No other statement may.
private def cases (n a b c : Nat) : List String :=
  let line (d : Nat) (s : String) := "".pushn ' ' d ++ s
  ["def main():", s!"    match {n}:", line a "case 1:", line (a + 1) "print(1)", line b "case 2:",
    line (b + 1) "print(2)", line c "case _:", line (c + 1) "print(3)", "    print(4)"]
#guard printed (cases 1 12 8 4) == some (.finished ["1", "4"])
#guard printed (cases 2 12 8 4) == some (.finished ["2", "4"])
#guard printed (cases 3 12 8 4) == some (.finished ["3", "4"])
#guard errorLine (cases 1 8 12 8) == some 5
#guard errorLine (cases 1 8 6 8) == some 7
#guard errorLine (cases 1 8 8 3) == some 7
#guard errorLine ["def main():", "    if True:", "            print(1)", "        print(2)"] == some 4

-- A name on the line after its `def` is misplaced. After `struct`, `trait` and
-- `var` a keyword there is no name, so the name is missing before it.
#guard errorLine (["def", "f():", "    pass"] ++ main1) == some 2
#guard errorLine (["def", "3"] ++ main1) == some 1
#guard errorLine (["struct", "S:", "    pass"] ++ main1) == some 2
#guard errorLine (["struct", "var x: Int"] ++ main1) == some 1
#guard errorLine (["struct S:", "    var", "    var y: Int"] ++ main1) == some 2

-- In the parentheses of an import neither a `,` nor an `as` starts a line.
#guard errorLine (["from std.math import (sqrt", "    , floor)"] ++ main1) == some 2
#guard errorLine (["from std.math import (sqrt", "    as s)"] ++ main1) == some 2

end MojoGrimoireTest.Parse.Layout
