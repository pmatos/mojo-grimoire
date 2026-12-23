import MojoGrimoireProofs.Soundness.InitializerWrite

/-!
Turning one field assignment into a caller-visible effect. The store
contract quantifies over all typed observations of a part. This includes
a delayed scalar operand, a forwarded field, and a whole struct enclosing
the write. None needs the entire cell to be whole.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

variable {prog other : Program} {t u : Ty} {v w : Value}

/-- Two whole values at the same type have the same shape. Every
typing of the first also holds of the second, even when the observation
uses another program's declarations. -/
theorem WholeValue.retype (before : WholeValue prog t v) (after : WholeValue prog t w)
    (observed : WholeValue other u v) : WholeValue other u w := by
  induction before using WholeValue.rec (motive_2 := fun ds fs _ =>
    ∀ {ds' gs}, WholeFields prog ds gs → WholeFields other ds' fs → WholeFields other ds' gs)
      generalizing u w with
  | scalar old =>
    cases observed with
    | scalar seen => cases ScalarValue.unique old seen; cases after with
      | scalar new => exact .scalar new
      | struct => cases old
    | struct => cases old
  | struct found fields ih =>
    cases after with
    | scalar sc => cases sc
    | struct found' next =>
      cases found.symm.trans found'
      cases observed with
      | scalar sc => cases sc
      | struct decl seen => exact .struct decl (ih next seen)
  | nil =>
    rename_i after observed
    cases after
    cases observed
    exact .nil
  | cons _ _ ih tail =>
    rename_i after observed
    cases after with
    | cons new rest =>
      cases observed with
      | cons seen later => exact .cons (ih new seen) (tail rest later)

/-- Each field found in a whole struct has a declaration. -/
theorem WholeFields.declared {ds fs} {f : Name} (whole : WholeFields prog ds fs)
    (look : fs.lookup f = some v) :
    ∃ t, (ds.find? (·.1 == f)).map (·.2) = some t ∧ WholeValue prog t v := by
  induction whole using WholeFields.rec (motive_1 := fun _ _ _ => True) with
  | nil => cases look
  | @cons g _ _ _ _ x _ _ ih =>
    simp only [List.lookup, List.find?_cons] at look ⊢
    split at look
    · rename_i eq
      cases look
      exact ⟨_, by simp [eq_of_beq eq], x⟩
    · rename_i ne
      obtain ⟨t, decl, typed⟩ := ih look
      have diff : g ≠ f := fun eq => by simp [eq] at ne
      exact ⟨t, by simpa only [beq_false_of_ne diff, Bool.false_eq_true] using decl, typed⟩
  | _ => trivial

end MojoGrimoire.Soundness
