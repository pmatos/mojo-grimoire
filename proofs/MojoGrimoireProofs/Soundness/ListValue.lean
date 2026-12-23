import MojoGrimoireProofs.Soundness.CallStore

/-!
The values that the locals of the fragment hold: an `Int`, a `Bool`, or a
list of either, every element complete. Such a value leaves `uninit`
when it is taken out of its cell, and has the same type after narrowing.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- The type of a local of the fragment: `Int`, `Bool`, or a list of
either. -/
def LocalTy (t : Ty) : Prop := (t = .int ∨ t = .bool) ∨ ∃ u, t = .list u ∧ (u = .int ∨ u = .bool)

end MojoGrimoire.Soundness
