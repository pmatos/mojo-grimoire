import MojoGrimoireProofs.Soundness.ScalarFunctions
import MojoGrimoireProofs.Soundness.SourceFragments
import MojoGrimoireProofs.Soundness.ListFunctionsV2
import MojoGrimoireProofs.Soundness.StructFunctionsV1Proof
import MojoGrimoireProofs.Soundness.Ended.Run

/-!
From the program as it is written to the program that runs. The elaborator
adds the ends of values to a program. A program that is sound as it is
written, and whose ends pass the check of `Soundness.Ended`, is sound with
them as well.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab MojoGrimoire.Interp

variable {p : SourceProgram}

/-- A run that compares with a sound one is sound: only the budget may end it early. -/
theorem Ended.Alike.allowed {r r' : Outcome × System} (alike : Ended.Alike r r') (sound : Allowed r'.1) : Allowed r.1 := by
  cases alike with
  | budget => trivial
  | stuck => exact absurd sound id
  | same => exact sound

/-- A program that is sound as it is written, for every fuel and stack depth, is
sound with the ends that the elaborator adds, if these pass the check. -/
theorem allowed_elaborated (ends : Ended.program (elaborateSource p).core = true)
    (written : ∀ fuel depth, Allowed (runMain p.core fuel depth)) (fuel depth : Nat) :
    Allowed (runMain (elaborateSource p).core fuel depth) := by
  obtain ⟨enough, alike⟩ := Ended.elaborated_alike p ends fuel depth {} printedLines
  exact (alike enough enough (Nat.le_refl _) (Nat.le_refl _)).allowed (written _ _)

end MojoGrimoire.Soundness
