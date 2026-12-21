import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run

/-!
Tests of a write to a call (#1010): `f(x) = e` and `f(x) += e` write
through the reference that the call returns. Each expected output is the
pinned compiler's, recorded under `tests/sweep/transfers/` (`rr_ic_at_set`,
`rr_ic_at_add`, `rr_ic_ug_set`).
-/

namespace MojoGrimoireTest.Parse.CallTargets

open MojoGrimoire.Core MojoGrimoire.Parse MojoGrimoire.Interp

/-- Parses and runs the function `at`, which returns a reference to its
argument, then `main` with the body `body`; a syntax error gives `none`. -/
private def runMain (body : List String) : Option Outcome :=
  let src := "def at(ref a: Int) -> ref[a] Int:\n    return a\n\n" ++
    "\n".intercalate ("def main():" :: body.map ("    " ++ ·))
  match parse src with
  | .ok prog => some (run prog 100000)
  | .error _ => none

#guard runMain ["var n = 1", "at(n) = 7", "print(n)"] == some (.finished ["7"])
#guard runMain ["var n = 1", "at(n) += 7", "print(n)"] == some (.finished ["8"])
#guard runMain ["var xs: List[Int] = [0, 1, 0]", "xs.unsafe_get(1) = 5", "print(xs[1])"] ==
  some (.finished ["5"])

end MojoGrimoireTest.Parse.CallTargets
