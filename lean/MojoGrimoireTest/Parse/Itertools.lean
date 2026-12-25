import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of loops over the iterators of `std.itertools` (#1825). Each expected
outcome is the compiler's (the pinned nightly), as `tests/sweep/itertools/`
records it, and "outside" is the model's own answer.
-/

namespace MojoGrimoireTest.Parse.Itertools

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- What a program does that imports `std.itertools`, whose `main` has a list
`ts` of 1 and 2 and then the lines `body`; `none` when it is not read. -/
private def runMain (body : List String) : Option Outcome :=
  let lines := ["from std.itertools import count, take, drop, take_while, drop_while, cycle, repeat, product",
    "def small(x: Int) -> Bool:", "    return x < 2",
    "def two() -> List[Int]:", "    return [1, 2]",
    "def main():", "    var ts: List[Int] = [1, 2]"] ++ body.map ("    " ++ ·)
  match parseSubset ("\n".intercalate lines) with
  | .ok prog => some (run prog 1000000)
  | .error _ => none

/-- What a loop over `e` prints, each element on a line. -/
private def elements (e : String) : Option (List String) :=
  match runMain [s!"for x in {e}: print(x)"] with
  | some (.finished ls) => some ls
  | _ => none

/-- The error that rejects a loop over `e`. -/
private def rejection (e : String) : Option CheckError :=
  match runMain [s!"for x in {e}: pass"] with
  | some (.rejected r) => some r.error
  | _ => none

-- Each function.
#guard elements "take(count(), 2)" == some ["0", "1"]
#guard elements "take(count(5, -2), 3)" == some ["5", "3", "1"]
#guard elements "take(count(step=3), 2)" == some ["0", "3"]
#guard elements "take(ts, 5)" == some ["1", "2"]
#guard elements "take(ts, -1)" == some []
#guard elements "drop(ts, 1)" == some ["2"]
#guard elements "drop(ts, -1)" == some ["1", "2"]
#guard elements "take_while(ts, small)" == some ["1"]
#guard elements "drop_while([1, 2, 1], small)" == some ["2", "1"]
#guard elements "take(cycle(ts), 3)" == some ["1", "2", "1"]
#guard elements "cycle(range(0))" == some []
#guard elements "repeat(7, times=2)" == some ["7", "7"]
#guard elements "product(ts, range(2))" == some ["(1, 0)", "(1, 1)", "(2, 0)", "(2, 1)"]
#guard elements "product([1], [2], [3], ts)" == some ["(1, 2, 3, 1)", "(1, 2, 3, 2)"]

-- With the iterators of the prelude.
#guard elements "zip(ts, drop(ts, 1))" == some ["(1, 2)"]
#guard elements "enumerate(product(ts, [3]))" == some ["(0, (1, 3))", "(1, (2, 3))"]

-- Arguments that do not fit.
#guard rejection "take(ts)" matches some (.noMatchingInit ..)
#guard rejection "product(ts)" matches some (.noMatchingInit ..)
#guard rejection "count(\"a\")" matches some (.typeMismatch ..)
#guard rejection "repeat(1, 2)" matches some (.arityMismatch ..)
#guard rejection "product(ts, take(two(), 1))" matches some (.noMatchingInit ..)

-- Two arguments that use one list.
#guard rejection "zip(ts, cycle(ts))" matches some (.argumentExclusivity ..)
#guard rejection "product(ts, take(ts, 1))" matches some (.argumentExclusivity ..)
#guard (elements "product(ts, ts)").map (·.length) == some 4

-- An iterator as a value, and `drop_while` after another (#1825).
#guard runMain ["var it = take(ts, 1)", "for t in it: print(t)"] == some (.finished ["1"])
#guard (runMain ["for a, b in zip(ts, drop_while(ts, small)): print(a, b)"]) matches some (.finished _)

end MojoGrimoireTest.Parse.Itertools
