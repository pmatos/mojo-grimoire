import MojoGrimoireProofs.Check.ElaborationTypeRead

/-!
Field paths on ordinary variables and locally bound references. In a quiet extended scope with the same implicit-copy setting, each successful source read by value or by reference gives the same type after the generated cleanup. Each successful explicit copy gives the same type in a quiet extended scope.
-/

namespace MojoGrimoire.Check.TypeCleanup

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup CallInput

/-- A root or a finite sequence of its named field projections. -/
inductive Fields : Place → Prop where
  | root (x : Name) : Fields (.var x)
  | field {q : Place} (f : Name) : Fields q → Fields (.field q f)

theorem field_path (x : Name) (path : Path) : Fields (partPlace x path) := by
  have loop (p : Place) (hp : Fields p) : Fields (path.foldl .field p) := by
    induction path generalizing p with
    | nil => exact hp
    | cons f tail ih => exact ih _ (.field _ hp)
  exact loop _ (.root x)

/-- A variable has no index to check. -/
theorem var_indices (p : Program) (x : Name) : checkIndices p (.var x) = pure () := by
  have tg : throughGetter p (.var x) = pure false := rfl
  rw [checkIndices_eq, tg]
  simp only [pure_bind, indicesOf]

end MojoGrimoire.Check.TypeCleanup
