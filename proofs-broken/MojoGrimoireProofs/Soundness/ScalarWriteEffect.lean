import MojoGrimoireProofs.Soundness.ScalarCheckState

/-!
A successful whole-variable assignment fills that variable, whether the
slot was previously blank or occupied. Every other local retains its
previous definite initialization and possible occupancy.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

/-- An assigned value satisfies the whole variable's new cell when the
checker records it as occupied. -/
theorem filledScalarCell {v : VarState} {w} (access : ScalarAccess v.access)
    (typed : ScalarValue v.ty w) (held : initialized v.held [] = false) : ScalarCell v w :=
  .filled access (.scalar typed) held

end MojoGrimoire.Soundness
