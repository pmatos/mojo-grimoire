import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of a struct local declared without a value inside a loop or `if`
body and filled field by field (D-0020, #793). The pinned compiler crashes
on these programs, or at `-O0` reports "operand #0 does not dominate this
use", so the suite cannot record them: each expected outcome here is what
the fixed compiler does, which is what the pin does for the same struct
assigned whole in the loop. A local left partly built at the end of its
block is rejected as `partiallyDestroyed`, under D-0003's rule. Each program is read as the driver reads it.
-/

namespace MojoGrimoireTest.Parse.FieldByFieldNested

open MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- The outcome of a run of the program whose `main` has the body lines
`ls`, after a `@fieldwise_init` struct `Pair` of two `Int` fields; `none`
when it is not read. -/
private def inMain (ls : List String) : Option Outcome :=
  let src := "\n".intercalate
    (["@fieldwise_init", "struct Pair(Movable):", "    var x: Int", "    var y: Int",
      "def main():"] ++ ls)
  match parseSubset src with
  | .ok prog => some (run prog 100000)
  | .error _ => none

-- Complete at the end of a `while` body: the pin crashes at both levels.
#guard inMain ["    var i = 0", "    while i < 2:", "        i += 1", "        var p: Pair",
    "        p.x = 1", "        p.y = 2", "        print(p.x, p.y)", "    print(i)"] ==
  some (.finished ["1 2", "1 2", "2"])

-- The corresponding `for` of D-0020 also crashes at both levels.
#guard inMain ["    for _ in range(2):", "        var p: Pair", "        p.x = 1",
    "        p.y = 2", "        print(p.x, p.y)"] ==
  some (.finished ["1 2", "1 2"])

-- The same with an `if` between the two fields, the program of #793.
#guard inMain ["    var i = 0", "    while i < 2:", "        i += 1", "        var p: Pair",
    "        p.x = 1", "        if i == 1:", "            pass", "        p.y = 2",
    "        print(p.x, p.y)", "    print(i)"] ==
  some (.finished ["1 2", "1 2", "2"])

-- Complete in an `if` body that ends in `return`: the pin crashes at its
-- default level, and `-O0` reports a dominance error.
#guard inMain ["    var i = 0", "    if i == 0:", "        var p: Pair", "        p.x = 1",
    "        p.y = 2", "        print(p.x)", "        return", "    print(i)"] ==
  some (.finished ["1"])

-- Complete in an `if` body with no `return`: the pin's default level
-- prints `1 2` and `0`, and `-O0` reports a dominance error.
#guard inMain ["    var i = 0", "    if i == 0:", "        var p: Pair", "        p.x = 1",
    "        p.y = 2", "        print(p.x, p.y)", "    print(i)"] ==
  some (.finished ["1 2", "0"])

-- Partly built at a `return` from an `if` body: the pin crashes at its
-- default level; the fixed compiler rejects it, as D-0003 rules.
#guard inMain ["    var i = 0", "    if i == 0:", "        var p: Pair", "        p.x = 1",
    "        return", "    print(i)"] ==
  some (.rejected ⟨"main", .partiallyDestroyed "p"⟩)

-- The control the pin builds and runs: the struct assigned whole in the
-- loop. The struct declared at the top of `main` is tested in
-- `MojoGrimoireTest.Parse.FieldByField`.
#guard inMain ["    var i = 0", "    while i < 2:", "        i += 1", "        var p: Pair",
    "        p = Pair(1, 2)", "        print(p.x, p.y)", "    print(i)"] ==
  some (.finished ["1 2", "1 2", "2"])

end MojoGrimoireTest.Parse.FieldByFieldNested
