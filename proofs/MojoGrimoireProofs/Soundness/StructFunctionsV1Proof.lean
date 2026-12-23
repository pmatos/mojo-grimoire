import MojoGrimoireProofs.Soundness.StructFunctionsV1

/-!
The first widening of `StructFunctions` fits the shared soundness proof.
A forwarded borrow is an argument at a particular position. It need
not be a scalar operand or a new construction. No argument is a list
element, even when the initializer takes a mutable scalar parameter.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

namespace StructFunctions.v1

theorem noIndex {prog P args ps} (h : arguments prog P args ps = true) :
    ∀ a ∈ args, ∀ p i, a ≠ .place (.index p i) := by
  induction args generalizing ps with
  | nil => simp
  | cons a rest ih =>
    simp only [arguments, Bool.and_eq_true] at h
    rintro e mem p i rfl
    rcases List.mem_cons.mp mem with eq | mem
    · simp [← eq, argument, expr, readsField, borrow, fieldRoot] at h
    · exact ih h.2 _ mem p i rfl

theorem noElement {prog P args ps} (h : arguments prog P args ps = true) :
    noElementMut args ps = true := by
  rw [noElementMut, List.all_eq_true]
  rintro ⟨a, prm⟩ mem
  have ha := noIndex h a (List.of_mem_zip mem).1
  apply Bool.or_eq_true_iff.mpr
  right
  split
  · exact (ha _ _ rfl).elim
  · rfl

end StructFunctions.v1

end MojoGrimoire.Soundness
