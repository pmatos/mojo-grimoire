import MojoGrimoireProofs.Soundness.InitializerFrame
import MojoGrimoireProofs.Soundness.RefWrite
import MojoGrimoireProofs.Soundness.ScalarLocals

/-!
Scalar assignments during construction. The store can grow while the
assigned expression runs, and its effects may include an earlier write
to the same parameter. The old value to destroy is the one present
after evaluating the expression.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

variable {prog : Program} {ps : List Param} {rest : Env} {store new : Array Value}

/-- Overwrites keep every parameter whole at its type, including
a borrowed field whose containing cell changes. -/
theorem ParamCellsAt.overwrite {fields parts} (cells : ParamCellsAt parts prog ps store rest)
    (grown : OverwritesAt fields rest store new)
    (valid : fields = [] ∨ checkProgram prog = .ok () := by left; rfl) :
    ParamCellsAt parts prog ps new rest := by
  refine ⟨cells.length, fun p b mem => ?_, cells.apart⟩
  obtain ⟨name, r, w, bound, part, whole, root⟩ := cells.cells p b mem
  refine ⟨name, r, ?_⟩
  rcases whole with whole | ⟨⟨u, ty⟩, value⟩
  · obtain ⟨next, now, typed⟩ := grown.whole part whole (fun _ _ => valid)
    exact ⟨next, bound, now, .inl typed, root.imp_right fun h => ⟨h.1, h.2.1, grown.root h.2.2⟩⟩
  · have atRoot := root.resolve_right fun h => h.2.1 u ty
    obtain ⟨i, path⟩ := r
    subst atRoot
    rw [partAt_root] at part
    rw [ty] at value
    cases value with
    | scalar typed => cases typed
    | list elem counted typed =>
      exact ⟨_, bound, by rw [partAt_root]; exact grown.list part,
        .inr ⟨⟨_, ty⟩, ty.symm ▸ LocalValue.list elem counted typed⟩, .inl rfl⟩

/-- Installing the same receiver on both sides preserves the relation
between a store and its scalar overwrites. -/
theorem Overwrites.setReceiver (grown : Overwrites rest store new) (loc : Nat) (w : Value) :
    Overwrites rest (store.setIfInBounds loc w) (new.setIfInBounds loc w) := by
  refine ⟨by simpa using grown.size, fun i lt => ?_⟩
  simp only [Array.size_setIfInBounds] at lt
  by_cases same : loc = i
  · subst i
    exact .inl (by rw [Array.getElem?_setIfInBounds_self_of_lt (Nat.lt_of_lt_of_le lt grown.size),
      Array.getElem?_setIfInBounds_self_of_lt lt])
  · rw [Array.getElem?_setIfInBounds_ne same, Array.getElem?_setIfInBounds_ne same]
    exact grown.changes i lt

end MojoGrimoire.Soundness
