import MojoGrimoire.Elab.Operands

/-!
Test of the slots that stay live while an operation runs (`MojoGrimoire.Elab.opDrops`).
The slots that die at the operation are found once, and not again for each slot
that the function owns, which took cubic time in the depth of nested calls
(#305). The result is the one of the direct definition.
-/

namespace MojoGrimoireTest.Elab.OperandDrops

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab

/-- The owned slots below one of the slots `live` that is not in `after`, found by
a test of `after` for every pair of slots. -/
private def pairwise (owned live after : List Place) : List Place :=
  owned.filter fun q => live.any fun p => !after.contains p && belowPlace p q

/-- Finding first which slots die changes no result. -/
theorem opDrops_live (owned : List Place) (direct : List (List Place × Bool)) (after : List Place) :
    (opDrops owned direct after).2.2 =
      let byRef := (direct.filter (!·.2)).foldl (fun acc d => union acc d.1) []
      let byVal := (direct.filter (·.2)).foldl (fun acc d => union (diff acc d.1) d.1) []
      let live := union (union after byRef) byVal
      union live (pairwise owned live after) := by
  simp only [opDrops, pairwise, List.any_filter]

end MojoGrimoireTest.Elab.OperandDrops
