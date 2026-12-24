import MojoGrimoireProofs.Soundness.SourcePrograms
import MojoGrimoire.Check.Program
import MojoGrimoire.Elab.Program

/-! The conditions of `SourceShape`. They hold of a program that source text
gives. A program with an internal name of the model, or with a conversion to a
named number type, does not meet them. An accepted program that meets them is
sound for any fuel and stack depth. -/

namespace MojoGrimoireTest.Soundness.SourcePrograms

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab MojoGrimoire.Interp MojoGrimoire.Soundness

/-- What the guards evaluate is all that the soundness of the program needs. -/
example (source : program.IsSource) (accepted : checkProgram program = .ok ())
    (free : ∀ fd ∈ program.funs, blockFree program fd.body = true)
    (calls : ∀ fd ∈ program.funs, sourceBlock program fd.body = true)
    (ends : Ended.program (elabProgram program) = true) (fuel depth : Nat) :
    Allowed (runMain program fuel depth) ∧ Allowed (runMain (elabProgram program) fuel depth) := by
  have fragment : ScalarFunctions program :=
    ⟨by simp [program, printing], fun fd mem => ⟨by revert fd; decide +kernel, free fd mem⟩⟩
  have shape : SourceShape program :=
    { plain := by constructor <;> simp [program, printing, frameMark]
      members := by simp [program, printing]
      fields := by simp [program, printing]
      funs := calls
      inits := by simp [program, printing]
      errors := by simp [PlainErrors, namesNoError, program, printing] }
  exact ⟨fragment.written (p := ⟨program, source⟩) shape accepted fuel depth,
    fragment.elaborated (p := ⟨program, source⟩) shape accepted ends fuel depth⟩

end MojoGrimoireTest.Soundness.SourcePrograms
