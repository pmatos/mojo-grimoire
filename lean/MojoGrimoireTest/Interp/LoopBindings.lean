import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run

/-!
Tests of how a `for` binds each element (#1594): `for var` binds a
variable of its own and `for ref` a reference that may change. Each
expected output is the pinned compiler's, recorded under
`tests/sweep/transfers/` (`lp_int_forvar`, `lp_int_forref`, `lp_rg_forvar`,
`lp_rg_forref`, `lp_ic_forref_rd`).
-/

namespace MojoGrimoireTest.Interp.LoopBindings

open MojoGrimoire.Core MojoGrimoire.Parse MojoGrimoire.Interp

/-- Parses and runs `main` with the body `body`; a syntax error gives
`none`. -/
private def runMain (body : List String) : Option Outcome :=
  match parse ("\n".intercalate ("def main():" :: body.map ("    " ++ ·))) with
  | .ok prog => some (run prog 100000)
  | .error _ => none

-- `for var` changes its own copy, and the list keeps its elements.
#guard runMain ["var xs: List[Int] = [1, 2]", "for var e in xs:", "    e += 10",
    "    print(e)", "print(xs[0], xs[1])"] == some (.finished ["11", "12", "1 2"])

-- `for ref` changes the list's elements.
#guard runMain ["var xs: List[Int] = [1, 2]", "for ref e in xs:", "    e += 10",
    "    print(e)", "print(xs[0], xs[1])"] == some (.finished ["11", "12", "11 12"])

-- Over a range, both bind a variable that may change.
#guard runMain ["for var i in range(2):", "    i += 5", "    print(i)"] ==
  some (.finished ["5", "6"])
#guard runMain ["for ref i in range(2):", "    i += 5", "    print(i)"] ==
  some (.finished ["5", "6"])

/-- Whether `o` rejects the function `f` for a place that may not change. -/
private def immutableIn (f : Name) : Option Outcome → Bool
  | some (.rejected ⟨g, .immutablePlace _⟩) => g == f
  | _ => false

-- A plain name may not change.
#guard immutableIn "main" (runMain ["for i in range(2):", "    i += 5"])

-- `for ref` over a list that may not change binds a reference that may not.
#guard immutableIn "bump" (match parse ("def bump(xs: List[Int]):\n    for ref e in xs:\n" ++
    "        e += 1\n\ndef main():\n    print(1)") with
  | .ok prog => some (run prog 100000)
  | .error _ => none)

end MojoGrimoireTest.Interp.LoopBindings
