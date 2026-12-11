import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of `break` and `continue` (#276): where they go, the values that die
before them, the flow checks across a loop's exits, and `notInLoop`. Each
expected outcome is the pinned compiler's, recorded with the suite
programs of `tests/conformance/` named beside it.
-/

namespace MojoGrimoireTest.Check.LoopExit

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- The outcome of a run of the program whose lines are `ls`; `none` when
it is not read. -/
private def runLines (ls : List String) : Option Outcome :=
  match parseSubset ("\n".intercalate ls) with
  | .ok prog => some (run prog 100000)
  | .error _ => none

/-- A struct `D` that prints its value when it dies, then the lines `ls`. -/
private def withD (ls : List String) : List String :=
  ["struct D:", "    var n: Int", "    def __init__(out self, n: Int):", "        self.n = n",
   "    def __deinit__(deinit self):", "        print(\"del\", self.n)"] ++ ls

-- `ownership/loop_exit_destroy`: a value of the body dies before a
-- `continue` and before a `break`, at its last use.
#guard runLines (withD ["def main():", "    var i = 0", "    while i < 4:", "        i += 1",
  "        var d = D(i)", "        if i == 2:", "            continue", "        if i == 3:",
  "            print(\"break at\", d.n)", "            break", "        print(\"end\", d.n)",
  "    print(\"after\", i)"]) ==
  some (.finished ["end 1", "del 1", "del 2", "break at 3", "del 3", "after 3"])
-- A `break` in a nested loop leaves that loop alone.
#guard runLines ["def main():", "    var i = 0", "    while i < 2:", "        i += 1",
  "        var j = 0", "        while True:", "            j += 1", "            if j == 2:",
  "                break", "        print(i, j)"] == some (.finished ["1 2", "2 2"])
-- `rejected/loop_break_uninit_join`: a variable assigned only on the path
-- of a `break` is uninitialized after the loop.
#guard runLines ["def main():", "    var x: Int", "    var i = 0", "    while i < 3:", "        i += 1",
  "        if i == 2:", "            x = 5", "            break", "    print(x)"] ==
  some (.rejected ⟨"main", .uninitializedUse (.var "x")⟩)
-- `rejected/loop_continue_moved`: a value moved before a `continue` is
-- moved at the next iteration's test.
#guard (runLines (withD ["def take(var d: D):", "    print(\"take\", d.n)", "def main():",
  "    var d = D(1)", "    var i = 0", "    while i < 3:", "        i += 1", "        if i == 2:",
  "            take(d^)", "            continue", "    print(\"after\")"])).any fun
    | .rejected ⟨"main", .uninitializedUse (.var "d")⟩ => true
    | _ => false
-- `ownership/loop_break_move_once`: a value moved just before a `break`
-- is not moved twice.
#guard runLines (withD ["def take(var d: D):", "    print(\"take\", d.n)", "def main():",
  "    var x = D(1)", "    var i = 0", "    while i < 3:", "        i += 1", "        if i == 1:",
  "            continue", "        take(x^)", "        break", "    print(\"after\", i)"]) ==
  some (.finished ["take 1", "del 1", "after 2"])
-- Outside any loop: `notInLoop`, the first one that can be reached, before
-- a missing return; one after a `return` cannot be reached.
#guard runLines ["def f() -> Int:", "    continue", "def main():", "    print(1)"] ==
  some (.rejected ⟨"f", .notInLoop "continue"⟩)
#guard runLines ["def main():", "    return", "    break"] == some (.finished [])
#guard runLines ["def f(b: Bool):", "    if b:", "        return", "    else:", "        return",
  "    continue", "def main():", "    f(True)", "    print(2)"] == some (.finished ["2"])

end MojoGrimoireTest.Check.LoopExit
