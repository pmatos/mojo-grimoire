import MojoGrimoire.Interp.Run
import MojoGrimoireProofs.Soundness.ScalarCallValue
import MojoGrimoireProofs.Soundness.StructEval
import MojoGrimoireProofs.Soundness.ScalarStore
import MojoGrimoireProofs.Soundness.ScalarPrintValue
import MojoGrimoireProofs.Soundness.ScalarLocals
import MojoGrimoireProofs.Soundness.ScalarWeaker
import MojoGrimoireProofs.Soundness.StructCallCheck
import MojoGrimoireProofs.Soundness.ScalarElab
import MojoGrimoireProofs.Soundness.ScalarAssignCheck
import MojoGrimoireProofs.Soundness.ScalarPrintCheck
import MojoGrimoireProofs.Soundness.ListDeclCheck
import MojoGrimoireProofs.Soundness.ScalarCallOperand
import MojoGrimoireProofs.Soundness.ScalarCheckExpr

/-!
A valid expression statement of the fragment gives its expression a type
and preserves the checker state except for recorded changes. A call also
has its setter and temporary-origin cases checked.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

/-- Checking a place of fields on a line of its own reaches no element and
so needs no initialized value: only the fields are typed. -/
theorem locateReadsFields (prog : Program) (s : Check.State) (p : Place) (x : Name)
    (steps : List MojoGrimoire.Interp.Step) (path : fieldSteps p = some (x, steps)) :
    CheckReads (locateReads prog p) s (fun _ => True) := by
  match p with
  | .var y =>
    rw [Check.locateReads_var]
    exact CheckReads.pure s trivial
  | .field q f =>
    rw [Check.locateReads_field]
    simp only [fieldSteps, Option.map_eq_some_iff] at path
    obtain ⟨⟨y, inner⟩, hq, -⟩ := path
    exact locateReadsFields prog s q y inner hq
  | .index q i => simp [fieldSteps] at path
  | .transferred q => simp [fieldSteps] at path
termination_by structural p

end MojoGrimoire.Soundness
