import MojoGrimoireProofs.Soundness.ScalarWrites

/-!
Scalar flow effects compose through branches and stabilize at the head
of a loop. Checking the same body a second time cannot discover a new
assignment to a cell that the first body check kept definitely empty.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

/-- The executable branch join admits all assignments from either side. -/
theorem ScalarChanges.branches {f g a left right}
    (yes : ScalarChanges f a left) (no : ScalarChanges g a right) :
    ScalarChanges (fun x => f x || g x) a
      (left.zipWith (fun v w => {joinMay v w with uninit := joinUninit v.uninit w.uninit}) right) := by
  induction yes generalizing right with
  | nil => cases no; exact .nil
  | cons h1 rest ih =>
    cases no with
    | cons h2 more =>
      apply ScalarChanges.cons _ (ih more)
      refine ⟨h1.layout, ?_, ?_⟩
      · intro full
        exact (initialized_join_root ..) ▸ (Bool.and_eq_true_iff.mpr ⟨h1.full full, h2.full full⟩)
      · change initialized (joinUninit _ _) [] = _
        rw [initialized_join_root, h1.empty, h2.empty]
        simp [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm]

/-- The incoming frame and one trip around a loop give the exact set
of cells that the checker may consider occupied at its next head. -/
theorem ScalarChanges.head {f a b} (body : ScalarChanges f a b) :
    ScalarChanges f a (a.zipWith joinMay b) := by
  induction body with
  | nil => exact .nil
  | cons h rest ih =>
    apply ScalarChanges.cons _ ih
    refine ⟨rfl, id, ?_⟩
    change initialized (joinUninit _ _) [] = _
    rw [initialized_join_root, h.empty]
    simp

/-- Two checks of the same body add no further possibly occupied cell
after the first. The second body exit satisfies the earlier head invariant. -/
theorem ScalarChanges.backedge {f start head after}
    (atHead : ScalarChanges f start head) (afterBody : ScalarChanges f head after) :
    ScalarWeaker after head := by
  induction atHead generalizing after with
  | nil => cases afterBody; exact .nil
  | cons h1 rest ih =>
    cases afterBody with
    | cons h2 more =>
      apply ScalarWeaker.cons _ (ih more)
      refine ⟨congrArg Prod.fst h2.layout, congrArg (fun x => x.2.1) h2.layout,
        congrArg (fun x => x.2.2) h2.layout, h2.full, ?_⟩
      intro vacant
      rw [h2.empty, vacant, Bool.true_and]
      have names := congrArg Prod.fst h1.layout
      simp only [scalarLayout] at names
      rw [← names]
      exact (Bool.and_eq_true_iff.mp (h1.empty ▸ vacant)).2

/-- Checking a second copy of the same body does not change the syntactic
set of outer variables it may assign. -/
theorem ScalarChanges.repeat {f a b c} (first : ScalarChanges f a b) (second : ScalarChanges f b c) :
    ScalarChanges f a c := by simpa using first.then_ second

end MojoGrimoire.Soundness
