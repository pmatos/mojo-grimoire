import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
For a compound assignment through an element of an Int, a failed SIMD
constraint on an inner index waits for instantiation (#822). Type and
flow errors still come first, as when reading the same place.
-/

namespace MojoGrimoireTest.Check.IndexLiteralOrder

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

private def outcome (source : String) : Option Outcome :=
  match parseSubset source with
  | .ok prog => some (run prog 100000)
  | .error _ => none

private def mainWith (s : String) : Option Outcome :=
  outcome ("def main():\n    var n: Int = 5\n    " ++ s)

#guard mainWith "n[[1, 2]][True] += 1" matches some (.rejected ⟨_, .typeMismatch .int .bool⟩)
#guard mainWith "n[[1, 2]][True] = n[[1, 2]][True] + 1" matches
  some (.rejected ⟨_, .typeMismatch .int .bool⟩)
#guard mainWith "print(n[[1, 2]][True])" matches some (.rejected ⟨_, .typeMismatch .int .bool⟩)
#guard mainWith "n[[1, 2]][True] = 1" matches some (.rejected ⟨_, .typeMismatch .int .bool⟩)
#guard mainWith "n[[1, 2]][[3, 4]][True] += 1" matches
  some (.rejected ⟨_, .typeMismatch .int .bool⟩)
#guard mainWith "n[[1, 2]][zz] += 1" matches some (.rejected ⟨_, .unknownVariable "zz"⟩)
#guard mainWith "n[[1, zz]][True] += 1" matches some (.rejected ⟨_, .unknownVariable "zz"⟩)
#guard mainWith "var i: Int\n    n[[1, 2]][i] += 1" matches
  some (.rejected ⟨_, .uninitializedUse (.var "i")⟩)
#guard mainWith "n[[1, 2]][0] += 1" matches some (.rejected ⟨_, .noMatchingInit .int⟩)

private def helper (index action : String) : Option Outcome :=
  outcome ("def f():\n    var n: Int = 5\n    n[[1, 2]][" ++ index ++ "] += 1\n" ++
    "\ndef main():\n    " ++ action)

#guard helper "True" "print(1)" matches some (.rejected ⟨"f", .typeMismatch .int .bool⟩)
#guard helper "0" "print(1)" == some (.finished ["1"])
#guard helper "0" "f()" matches some (.rejected ⟨"f", .noMatchingInit .int⟩)

end MojoGrimoireTest.Check.IndexLiteralOrder
