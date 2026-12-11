import MojoGrimoire.Soundness.ScalarMutCheck

/-!
The check of exclusivity of the variables a call passes `mut`. Each is
located at the variable it reaches (`mutLoc`), whole, so two clash
exactly when they reach the same variable, and the check succeeds only
when the variables they reach are pairwise distinct.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

namespace ScalarCheck

/-- The check of exclusivity, of variables passed `mut` after those in
`seen`, succeeds only when the variables they reach are pairwise distinct
and none of them is reached by one in `seen`. -/
theorem exclusiveGo (s : Check.State) (vars : List VarState) :
    ∀ (xs ys : List Name), CheckReads (checkExclusive.go (xs.map (mutLoc vars)) (ys.map (mutLoc vars))) s
      (fun _ => (xs.map (varRoot vars)).Nodup ∧ ∀ x ∈ xs, varRoot vars x ∉ ys.map (varRoot vars))
  | [], _ => by unfold checkExclusive.go; exact CheckReads.pure _ ⟨.nil, by simp⟩
  | x :: xs, ys => by
    rw [List.map_cons]
    unfold checkExclusive.go
    dsimp only
    split
    · exact CheckReads.bind (CheckReads.fail (post := fun _ => False) _) fun _ f => f.elim
    · rename_i h
      have away : varRoot vars x ∉ ys.map (varRoot vars) ∧ varRoot vars x ∉ xs.map (varRoot vars) := by
        simp [mutLoc, PassedLoc.located, clashes, shapesOverlap, PassedLoc.immutable] at h
        refine ⟨fun m => ?_, fun m => ?_⟩ <;> simp only [List.mem_map] at m <;>
          obtain ⟨a, mem, eq⟩ := m
        · exact h.1 a mem eq.symm
        · exact h.2 a mem eq.symm
      have rest := exclusiveGo s vars xs (x :: ys)
      rw [List.map_cons] at rest
      refine rest.weaken fun _ ⟨nodup, others⟩ => ⟨List.nodup_cons.mpr ⟨away.2, nodup⟩, ?_⟩
      intro z mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact away.1
      · exact fun inYs => others z mem (by rw [List.map_cons]; exact List.mem_cons_of_mem _ inYs)

/-- The check of exclusivity of the variables passed `mut` succeeds only
when the variables they reach are pairwise distinct. -/
theorem exclusiveMut (s : Check.State) (vars : List VarState) (xs : List Name) :
    CheckReads (checkExclusive (xs.map (mutLoc vars))) s (fun _ => (xs.map (varRoot vars)).Nodup) :=
  (exclusiveGo s vars xs []).weaken fun _ h => h.1

end ScalarCheck

end MojoGrimoire.Soundness
