import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
The pin's reachability rules for flow (#265). The programs in
`order/flow_reach_*` record both accepted and rejected paths. These
checks also distinguish exact diagnostic sites, the paths inside
expressions, and the checks belonging to the other phases.
-/

namespace MojoGrimoireTest.Check.Reach
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

private def result (ls : List String) : Option Outcome :=
  match parseSubset ("\n".intercalate ls) with
  | .ok prog => some (run prog 5000)
  | .error _ => none

private def test (ls : List String) : Option Outcome :=
  result (["def main():", "    var x: Int"] ++ ls.map ("    " ++ ·))

private def uninit (x : Name) : Option Outcome :=
  some (.rejected ⟨"main", .uninitializedUse (.var x)⟩)

-- Only paths reaching the join contribute. Nested literal tests cannot
-- revive a dead path. Both paths remain when a variable decides.
#guard test ["if False:", "    if True:", "        print(x)", "else:", "    x = 1",
  "print(x)"] == some (.finished ["1"])
#guard test ["if not (3 < 4):", "    print(x)", "print(2)"] == some (.finished ["2"])
#guard test ["if 4611686018427387904 * 4 == 0:", "    print(x)", "print(7)"] ==
  some (.finished ["7"])
#guard test ["if True == False:", "    print(x)", "var y: Int", "print(y)"] == uninit "y"
#guard test ["var b = False", "if b:", "    print(x)"] == uninit "x"
#guard test ["if False and True:", "    print(x)"] == uninit "x"

-- A jump cuts off its own path. A true loop can leave only through
-- a reachable break targeting that loop.
#guard test ["while False:", "    print(x)", "print(1)"] == some (.finished ["1"])
#guard test ["while True:", "    if False:", "        continue", "    x = 4", "    break",
  "print(x)"] == some (.finished ["4"])
#guard test ["var b = True", "while b:", "    x = 4", "    break", "print(x)"] == uninit "x"
#guard test ["while True:", "    if False:", "        break", "    return", "print(x)"] ==
  some (.finished [])
#guard test ["while True:", "    break", "    print(x)", "print(1)"] == some (.finished ["1"])
#guard test ["var i = 0", "while i < 1:", "    i += 1", "    continue", "    print(x)",
  "print(i)"] == some (.finished ["1"])
#guard result ["def f() -> Int:", "    if True:", "        return 7",
  "def main():", "    print(f())"] == some (.finished ["7"])
#guard result ["def f() -> Int:", "    if False:", "        return 7",
  "def main():", "    print(f())"] == some (.rejected ⟨"f", .missingReturn "f"⟩)
#guard result ["def f() -> Int:", "    var x: Int", "    return 1", "    print(x)",
  "def main():", "    print(f())"] == some (.finished ["1"])
#guard result ["def f():", "    while True:", "        continue", "        break",
  "    continue", "def main():", "    print(1)"] == some (.finished ["1"])
#guard result ["def f():", "    var x: Int", "    print(x)", "def main():", "    print(1)"] ==
  some (.rejected ⟨"f", .uninitializedUse (.var "x")⟩)

-- Flow skips a literal-decided operand. Names there must still resolve
-- and wrong-length literals still instantiate pending #346.
#guard test ["print(False and x == 0)", "print(True or x == 0)",
  "print((3 > 4) and x == 0)"] == some (.finished ["False", "True", "False"])
#guard test ["print(True and x == 0)"] == uninit "x"
#guard test ["var b = False", "print(b and x == 0)"] == uninit "x"
#guard test ["print(False and missing == 0)"] ==
  some (.rejected ⟨"main", .unknownVariable "missing"⟩)
#guard test ["if False:", "    print(missing)", "print(x)"] ==
  some (.rejected ⟨"main", .unknownVariable "missing"⟩)
#guard test ["print(x)", "if True:", "    return", "break"] == uninit "x"
#guard match test ["print(False and ([1] != [[1, 2, 3]]))"] with
  | some (.rejected ⟨"main", .noMatchingInit ..⟩) => true
  | _ => false

end MojoGrimoireTest.Check.Reach
