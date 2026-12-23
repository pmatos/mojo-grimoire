import MojoGrimoireProofs.Soundness.ListStore
import MojoGrimoireProofs.Soundness.ScalarCallValue

/-! A list method, which is no operator method, resolves its receiver, a list variable that is no
reference, and evaluates any scalar operand before updating the selected list cell. -/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- A checked list receiver is a writable list variable, initialized when the
checker enforces initialization. -/
def ListReceiver (strict : Prop) (vars : List VarState) (x : Name) (u : Ty) : Prop :=
  ∃ v, vars.find? (·.name == x) = some v ∧ ScalarAccess v.access ∧ v.ty = .list u ∧
    (u = .int ∨ u = .bool) ∧ v.access ≠ .readOnly ∧ (strict → initialized v.uninit [] = true)

end MojoGrimoire.Soundness
