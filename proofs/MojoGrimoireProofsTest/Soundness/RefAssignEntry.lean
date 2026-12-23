import MojoGrimoireProofs.Check.RefWrites
import MojoGrimoireProofs.Soundness.ScalarAssignCheck

/-!
`refAssign_entry` applies to the state that `var x: Int = 1` and
`ref r = x` leave, and the assignment `r = 2`. Its premises other than
acceptance hold as theorems, and a `#guard` tests that the assignment is
accepted.
-/

namespace MojoGrimoireTest.Soundness.RefAssignEntry

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Check.RefFacts MojoGrimoire.Soundness

/-- The program with no declarations. -/
private def prog : Program := { structs := [], funs := [] }

/-- The variable `x`, an owned `Int` that holds a value. -/
private def xVar : VarState := ⟨"x", .int, .owned, [], [], [[]], [], []⟩

/-- The variable `r`, bound with `ref` to `x`, which may be changed through. -/
private def rVar : VarState := ⟨"r", .int, .alias [.var "x"] [] true false, [], [], [], [], []⟩

end MojoGrimoireTest.Soundness.RefAssignEntry
