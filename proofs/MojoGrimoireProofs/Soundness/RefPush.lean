import MojoGrimoireProofs.Soundness.ScalarLocals
import MojoGrimoireProofs.Soundness.ScalarWeaker

/-!
Binding a reference with `ref r = y`, to a variable `y` that is either no
reference or a reference into a whole variable, keeps the scalar frame,
whether or not `y` holds a value. The reference points into the variable
that `y` is, or that `y` points into: a chain of references resolves to
the variable at its root, which may change where the new reference may
be changed through. The run binds `r` at the place of `y`'s binding,
changes no cell, and adds no cell.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- A variable of such a shape may point into no temporary. -/
theorem VarShape.notTemp {a : Access} (shape : VarShape a) : ∀ os m sub, a ≠ .alias os m sub true := by
  intro os m sub eq
  subst eq
  rcases shape with plain | ⟨z, m, sub, same⟩
  · rcases plain with h | h | h <;> cases h
  · cases same

end MojoGrimoire.Soundness
