import MojoGrimoire.Interp.Value

/-!
The parts of a value, named by paths of fields and elements, when one of
them is replaced. The replaced part is the new one, and every part that is
neither inside it nor around it stays the same. A part that holds
something can be replaced. What is left of a value that was taken out
holds nothing, and what holds nothing cannot be read.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Interp

/-- Looking up a field once the fields named `f` hold `new`. -/
theorem lookup_replace (f g : Name) (new : Value) (fs : List (Name × Value)) :
    (fs.map fun x => if x.1 = f then (x.1, new) else (x.1, x.2)).lookup g =
      if g = f then (fs.lookup g).map fun _ => new else fs.lookup g := by
  induction fs with
  | nil => simp
  | cons x fs ih =>
    rw [List.map_cons]
    by_cases hf : x.1 = f <;> by_cases hg : g = x.1
    · simp [List.lookup, hf, hg]
    · have hg' : g ≠ f := hf ▸ hg
      simp only [hf, ite_true, List.lookup, beq_eq_false_iff_ne.mpr hg', ih, hg', ite_false]
    · simp [List.lookup, hf, hg]
    · simp only [hf, ite_false, List.lookup, beq_eq_false_iff_ne.mpr hg, ih]

/-- Two paths part ways: neither leads to a part of what the other leads to. -/
def Diverge (p q : List Step) : Prop := ¬ p <+: q ∧ ¬ q <+: p

theorem Diverge.symm {p q : List Step} (h : Diverge p q) : Diverge q p := ⟨h.2, h.1⟩

theorem Diverge.tail {a : Step} {p q : List Step} (h : Diverge (a :: p) (a :: q)) : Diverge p q :=
  ⟨fun le => h.1 (List.cons_prefix_cons.mpr ⟨rfl, le⟩), fun le => h.2 (List.cons_prefix_cons.mpr ⟨rfl, le⟩)⟩

end MojoGrimoire.Soundness
