import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Statements that only name a place (#1582): `s[i]` alone calls no getter where
the struct of `s` has a setter beside it, but the index is evaluated. The
programs are among those of `tests/sweep/named-places/`.
-/

namespace MojoGrimoireTest.Parse.UnreadPlaces

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- `B` has a getter and a setter, `G` only a getter. -/
private def declarations : List String :=
  ["struct B(Movable):", "    var n: Int", "    def __init__(out self):", "        self.n = 1",
   "    def __getitem__(self, i: Int) -> Int:", "        print(\"get\", i)", "        return i",
   "    def __setitem__(mut self, i: Int, v: Int):", "        pass",
   "struct G(Movable):", "    var n: Int", "    def __init__(out self):", "        self.n = 1",
   "    def __getitem__(self, i: Int) -> Int:", "        print(\"get\", i)", "        return i",
   "def ix(i: Int) -> Int:", "    print(\"ix\", i)", "    return i"]

/-- The outcome of `main` with the lines `body`, after the declarations. -/
private def outcome (body : List String) : Option Outcome :=
  (parseSubset ("\n".intercalate (declarations ++ "def main():" :: body.map ("    " ++ ·)))).toOption.map (run · 100000)

#guard outcome ["var b = B()", "b[ix(1)]"] == some (.finished ["ix 1"])
#guard outcome ["var b = B()", "b[b[ix(1)]]"] == some (.finished ["ix 1"])
#guard outcome ["var b = B()", "_ = b[ix(1)]"] == some (.finished ["ix 1", "get 1"])
#guard outcome ["var g = G()", "g[ix(1)]"] == some (.finished ["ix 1", "get 1"])
#guard outcome ["var b: B", "b[1]"] == some (.finished [])
#guard outcome ["var b = B()", "b[\"a\"]"] matches some (.rejected _)

end MojoGrimoireTest.Parse.UnreadPlaces
