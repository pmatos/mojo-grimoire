import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of calls of `vectorize` of `std.algorithm` (#2054). Each expected
outcome is the compiler's (the pinned nightly), as `tests/sweep/vectorize/`
records it, and "outside" is the model's own answer.
-/

namespace MojoGrimoireTest.Parse.Vectorize

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- What a program does that imports `vectorize`, whose `main` has a function
`f` of a width and an index, a function `g` that takes a number of indices
too, and then the lines `body`; `none` when it is not read. -/
private def runMain (body : List String) : Option Outcome :=
  let lines := ["from std.algorithm import vectorize", "def main() raises:",
    "    def f[w: Int](i: Int):", "        print(w, i)",
    "    def g[w: Int](i: Int, n: Int):", "        print(w, i, n)",
    "    def bad[w: Int](i: Int) -> Int:", "        return i"] ++ body.map ("    " ++ ·)
  match parseSubset ("\n".intercalate lines) with
  | .ok prog => some (run prog 1000000)
  | .error (.rejected r) => some (.rejected r)
  | .error _ => none

/-- The calls that the line `l` makes, each as its width and its arguments. -/
private def calls (l : String) : Option (List String) :=
  match runMain [l] with
  | some (.finished ls) => some ls
  | _ => none

/-- The error that rejects the line `l`. -/
private def rejection (l : String) : Option CheckError :=
  match runMain [l] with
  | some (.rejected r) => some r.error
  | _ => none

-- Whole groups, then single indices.
#guard calls "vectorize[4](9, f)" == some ["4 0", "4 4", "1 8"]
#guard calls "vectorize[4](3, f)" == some ["1 0", "1 1", "1 2"]
#guard calls "vectorize[4](0, f)" == some []
#guard calls "vectorize[2, unroll_factor=2](5, f)" == some ["2 0", "2 2", "1 4"]
#guard calls "vectorize[2](closure=f, size=2)" == some ["2 0"]

-- The size in the brackets: a rest that is a power of two is one group.
#guard calls "vectorize[4, size=6](f)" == some ["4 0", "2 4"]
#guard calls "vectorize[4, size=7](f)" == some ["4 0", "1 4", "1 5", "1 6"]

-- A function that takes the number of indices.
#guard calls "vectorize[4](6, g)" == some ["4 0 4", "4 4 2"]

-- A negative size is rounded down as an unsigned number.
#guard calls "vectorize[4](-3, f)" == some ["1 -4"]

-- Calls that do not fit.
#guard rejection "vectorize[4](3, bad)" matches some (.noMatchingInit ..)
#guard rejection "vectorize[4](f, 3)" matches some (.noMatchingInit ..)
#guard rejection "vectorize[width=4](3, f)" matches some (.noMatchingInit ..)
#guard (rejection "vectorize[0](3, f)").isSome

-- Outside the subset: a function that is not given by its name.
#guard runMain ["vectorize[4](3, lambda[w: Int](i: Int) {}: print(i))"] == none

end MojoGrimoireTest.Parse.Vectorize
