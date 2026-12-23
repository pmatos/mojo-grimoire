import MojoGrimoire.Check.Elaboration

/-!
Folding looks at source values throughout a program. The elaborator inserts
ownership operations but preserves each value seen by this diagnostic.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core MojoGrimoire.Elab

namespace FoldPreservation

theorem folds_append (a b : List Stmt) : blockFolds (a ++ b) = (blockFolds a || blockFolds b) := by
  induction a with
  | nil => simp [blockFolds]
  | cons s rest ih => simp [blockFolds, ih, Bool.or_assoc]

theorem folds_dropList (l : List Place) (ifPresent : Place → Bool) :
    blockFolds (l.map fun p => if ifPresent p then .dropIfPresent p else .drop p) = false := by
  induction l with
  | nil => rfl
  | cons p rest ih => cases h : ifPresent p <;> simp [blockFolds, Stmt.folds, h, ih]

theorem folds_drops (owned d : List Place) (ifPresent : Place → Bool) :
    blockFolds (drops owned d ifPresent) = false := by
  unfold drops
  exact folds_dropList _ ifPresent

theorem folds_tempDecls (ds : List (Nat × Ty)) : blockFolds (tempDecls ds) = false := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [tempDecls, List.map_cons, List.reverse_cons, folds_append] at *
    simp [ih, blockFolds, Stmt.folds]

theorem folds_withTemps (s : Stmt) (acc : Temps) : blockFolds (withTemps s acc).1 = Stmt.folds s := by
  simp [withTemps, folds_append, folds_tempDecls, blockFolds]

end FoldPreservation

open FoldPreservation

/-- Skipping the entry drop of the out result keeps the dead constant tests. -/
theorem folds_skipEntry (r : Name) (b : List Stmt) : blockFolds (skipEntry r b) = blockFolds b := by
  induction b with
  | nil => rfl
  | cons s rest ih =>
    cases s with
    | drop p =>
      simp only [skipEntry]
      split <;> simp [blockFolds, Stmt.folds, ih]
    | _ => rfl

end MojoGrimoire.Check
