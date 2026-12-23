import MojoGrimoireProofs.Soundness.ScalarControl
import MojoGrimoireProofs.Soundness.ScalarWritesJoin

/-!
The interpreter follows one branch and can run a loop any number of
times. The checker joins both branch exits and may check a loop body
again. The assignment effects obtained from those body checks supply the
frame at each control-flow join, including the loop backedge.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

variable {prog : Program}

/-- Effects described by equal write predicates are the same effects. -/
theorem ScalarChanges.congr {f g : Name → Bool} {a b} (same : ∀ x, f x = g x)
    (changes : ScalarChanges f a b) : ScalarChanges g a b := funext same ▸ changes

/-- A frame satisfies its own initialization and vacancy requirements. -/
theorem ScalarWeaker.refl (vs : List VarState) : ScalarWeaker vs vs := by
  induction vs with
  | nil => exact .nil
  | cons _ rest ih => exact .cons ⟨rfl, rfl, rfl, id, id⟩ ih

end MojoGrimoire.Soundness
