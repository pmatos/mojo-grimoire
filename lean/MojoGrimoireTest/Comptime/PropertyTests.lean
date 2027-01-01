import MojoGrimoireTest.SourceText

/-!
Tests of `std.testing.prop` (#2508). The rule is checked by the probes of
`tests/sweep/property-tests/` and its two sibling folders; these are tests of
what those cannot show: that the texts of the library leave their other names
to the program, and which name a call of `strategy` gets.
-/

namespace MojoGrimoireTest.Comptime.PropertyTests

open MojoGrimoire.Core MojoGrimoire.Comptime MojoGrimoire.Parse MojoGrimoireTest.SourceText

-- The program may declare the names that it does not import.
#guard prints "from std.testing.prop import Rng
def PropTest() -> Int:
    return 7
def main() raises:
    var r = Rng(seed=1)
    print(r.rand_uint(max=9), PropTest())
" ["8 7"]

-- It may also declare those that the texts keep for themselves.
#guard prints "from std.testing.prop import Rng
struct T[n: Int]:
    pass
def _PropTestError_() -> Int:
    return 7
def main() raises:
    var r = Rng(seed=1)
    print(r.rand_uint(max=9), _PropTestError_())
" ["8 7"]

#guard withLibraryName "Rng_(seed=1)" "Rng" == "Rng(seed=1)"
#guard withLibraryName "Rng_(seed=1)" "Strategy" == "Rng_(seed=1)"

-- A call that sees all extensions keeps its name, and any other says which it sees.
#guard seenMethod "strategy" strategyTypes == "strategy"
#guard seenMethod? (seenMethod "strategy" ["_ListStrategy"]) == some ("strategy", ["_ListStrategy"])
#guard seenMethod? (seenMethod "utf8_strategy" []) == some ("utf8_strategy", [])
#guard writtenMethod (seenMethod "strategy" []) == "strategy"
#guard writtenMethod "value" == "value"

/-- The names of the calls of `strategy` in the one file `source`, once they say what they see, if
the rest of its text is as it was. -/
private def marked (source : String) : Option (List Name) := do
  let ts ← shownTokens? "main" source
  let own := (lexAll source).tokens
  let rest := ts.drop (ts.length - own.length)
  guard (withStrategyCalls (strategyCalls own) rest == own)
  return strategyCalls rest

-- A program of one file keeps its names and its text, whatever its words are.
#guard marked "# a strategy for testing
def main():
    print(1)
" == none
#guard marked "from std.testing import assert_equal
def strategy() -> Int:
    return 1
def main() raises:
    assert_equal(strategy(), 1)
" == none
#guard marked "from std.testing.prop import Strategy
def fast():
    pass
def main() raises:
    var s = Int8.strategy()
    fast()
" == some ["strategy"]
#guard marked "from std.testing.prop.strategy.list_strategy import *
def main() raises:
    var s = Int8.strategy()
" == some [seenMethod "strategy" ["_ListStrategy"]]

/-- Whether a call in `checks` sees `strategy`, in the program of the main file `main` and the file `checks`. -/
private def seenIn (main checks : String) : Option Bool :=
  (joinFiles ⟨[(["main"], .file main), (["checks"], .file checks)], ["main"]⟩).toOption.map
    (·.tokens.any (·.tok == .ident "_SIMDStrategy"))

private def checks : String := "from std.testing.prop import Rng
def check():
    var r = Rng(seed=1)
    var s = Int8.strategy()
"

-- The package has the extensions once a file takes `Strategy` from it, by name or by path, but
-- not when a star brings that name or when it comes from another module (`vp_*`).
#guard seenIn "from std.testing.prop import Strategy
from checks import check
def main():
    check()
" checks == some true
#guard seenIn "from std.testing import prop
from checks import check
def g[S: prop.Strategy](s: S):
    check()
" checks == some true
#guard seenIn "from std.testing.prop import *
from checks import check
def g[S: Strategy](s: S):
    check()
" checks == some false
#guard seenIn "from std.testing.prop.strategy import Strategy
from checks import check
def main():
    check()
" checks == some false

-- The docstring of the file goes, so the imports of the library stand first.
#guard ((shownTokens? "main" "\"\"\"A docstring.\"\"\"
from std.testing.prop import Strategy
def main() raises:
    var s = Int8.strategy()
").bind (·.head?)).map (·.tok) == some (.ident "from")

-- A default value names a parameter by itself or in brackets, not in a text, as a member or before `=`.
#guard namesParameter "T" (.call "T" [])
#guard namesParameter "n" (.binary .add (.place (.var "n")) (.int 1))
#guard !namesParameter "T" (.str "T")
#guard !namesParameter "T" (.place (.field (.var "p") "T"))

end MojoGrimoireTest.Comptime.PropertyTests
