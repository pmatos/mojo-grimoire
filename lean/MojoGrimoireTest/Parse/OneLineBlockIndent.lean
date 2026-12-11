import MojoGrimoire.Parse.Subset

/-!
Tests of a line indented further than a one-line `if`, `elif` or `else`
block before it (D-0024, #930). The pinned compiler accepts such a line
and never runs it; the fixed compiler rejects it, as it rejects the same
line after a one-line `while`. The suite cannot compare the model's syntax
error with the compiler's parse error, so the rejections are pinned here.
Each program is read as the driver reads it.
-/

namespace MojoGrimoireTest.Parse.OneLineBlockIndent

open MojoGrimoire.Parse

/-- The line of the syntax error in the program whose `main` has the
body lines `ls`; `none` when it is read, or rejected for another reason. -/
private def errorLine (ls : List String) : Option Nat :=
  match parseSubset ("\n".intercalate ("def main():" :: ls)) with
  | .error (.syntax e) => some e.line
  | _ => none

-- The reproducer: the pin prints `1`, `3`.
#guard errorLine ["    if True: print(1)", "        print(2)", "    print(3)"] == some 3

-- After a one-line `if` whose block does not run, then an `else`: the pin
-- prints `5`, `3`.
#guard errorLine ["    var x = 0", "    if x == 1: print(1)", "        print(2)",
    "    else: print(5)", "    print(3)"] == some 4

-- After a one-line `elif`: the pin prints `4`, `3`.
#guard errorLine ["    var x = 0", "    if x == 1: print(1)", "    elif x == 0: print(4)",
    "        print(2)", "    print(3)"] == some 5

-- After a one-line `else`: the pin prints `4`, `3`.
#guard errorLine ["    var x = 0", "    if x == 1: print(1)", "    else: print(4)",
    "        print(2)", "    print(3)"] == some 5

-- Two deeper lines: the pin prints `1`, `3`.
#guard errorLine ["    var x = 0", "    if x == 0: print(1)", "        print(2)",
    "        print(6)", "    print(3)"] == some 4

-- The control: the same lines at the block's own indentation are read.
#guard errorLine ["    if True: print(1)", "    print(2)", "    print(3)"] == none

end MojoGrimoireTest.Parse.OneLineBlockIndent
