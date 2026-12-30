import MojoGrimoire.Driver.Main

/-!
Tests of `std.testing.prop` (#2508). The rule is checked by the probes of
`tests/sweep/property-tests/` and its two sibling folders; these are tests of
what those cannot show: that the texts of the library leave their other names
to the program, and which name a call of `strategy` gets.
-/

namespace MojoGrimoireTest.Comptime.PropertyTests

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp MojoGrimoire.Driver

/-- What the program `source` prints, if it runs to its end. -/
private def prints (source : String) (out : List String) : Bool :=
  match parseSubset source with
  | .ok prog => match (runIn prog {} 100000).1 with
    | .finished found => found == out
    | _ => false
  | .error _ => false

-- The program may declare the names that it does not import.
#guard prints "from std.testing.prop import Rng
def PropTest() -> Int:
    return 7
def main() raises:
    var r = Rng(seed=1)
    print(r.rand_uint(max=9), PropTest())
" ["8 7"]

#guard withLibraryName "Rng_(seed=1)" "Rng" == "Rng(seed=1)"
#guard withLibraryName "Rng_(seed=1)" "Strategy" == "Rng_(seed=1)"

-- A call that sees all extensions keeps its name, and any other says which it sees.
#guard seenMethod "strategy" strategyTypes == "strategy"
#guard seenMethod? (seenMethod "strategy" ["_ListStrategy"]) == some ("strategy", ["_ListStrategy"])
#guard seenMethod? (seenMethod "utf8_strategy" []) == some ("utf8_strategy", [])
#guard writtenMethod (seenMethod "strategy" []) == "strategy"
#guard writtenMethod "value" == "value"

end MojoGrimoireTest.Comptime.PropertyTests
