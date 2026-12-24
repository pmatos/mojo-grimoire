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

/-- A nested block can discharge any weaker description of its outer cells. -/
theorem RunsScope.weaken {prog res before after target live body}
    (run : RunsScope prog res before after live body)
    (less : ScalarWeaker after target) : RunsScope prog res before target live body := by
  intro fuel env m calls frame
  exact (run fuel env m calls frame).weaken
    (fun _ _ result => ⟨result.1, result.2.1.weaken less, result.2.2⟩)

end MojoGrimoire.Soundness
