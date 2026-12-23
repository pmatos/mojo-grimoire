import MojoGrimoireProofs.Check.ElaborationStorage
import MojoGrimoire.Check.Fit
import MojoGrimoireProofs.Check.EnvCases

/-!
The checker reads a program's declarations, never its bodies, when it
decides whether a value is used by value, locates an operand, records
what an argument changes, or checks the
literal and `range` forms of a list. So each of these actions is the same
action under the elaborated program as under the source program, on every
state, with the same errors (#38).
-/

namespace MojoGrimoire.Check.SwapPreservation

open MojoGrimoire.Core MojoGrimoire.Elab DeclPreservation StoragePreservation

theorem requireCopyable_eq (p : Program) (t : Ty) :
    requireCopyable (elabProgram p) t = requireCopyable p t := by
  simp only [requireCopyable, copyingOf_eq]

end MojoGrimoire.Check.SwapPreservation
