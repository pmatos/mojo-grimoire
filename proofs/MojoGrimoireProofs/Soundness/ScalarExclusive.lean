import MojoGrimoireProofs.Soundness.ScalarMutCheck

/-!
The check of exclusivity of the variables a call passes `mut`. Each is
located at the variable it reaches (`mutLoc`), whole, so two clash
exactly when they reach the same variable, and the check succeeds only
when the variables they reach are pairwise distinct.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

namespace ScalarCheck

/-- If the locations passed to a call include the mutable variables
in order, no two of them reach the same whole variable. -/
theorem exclusiveGo {s out : Check.State} {locs : List PassedLoc} (vars : List VarState)
    (ok : (checkExclusive locs).run s = .ok ((), out)) (xs : List Name)
    (sub : List.Sublist (xs.map (mutLoc vars)) locs) : (xs.map (varRoot vars)).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    rw [List.map_cons] at sub ⊢
    refine List.nodup_cons.mpr ⟨?_, ih (List.sublist_of_cons_sublist sub)⟩
    intro same
    obtain ⟨y, mem, eq⟩ := List.mem_map.mp same
    obtain ⟨left, right, split, here, later⟩ := List.cons_sublist_iff.mp sub
    obtain ⟨pre, mid, pos⟩ := List.append_of_mem here
    have other : mutLoc vars y ∈ right := later.subset (List.mem_map_of_mem mem)
    have atX : locs = pre ++ mutLoc vars x :: (mid ++ right) := by
      rw [split, pos, List.append_assoc, List.cons_append]
    exact Check.RefFacts.checkExclusive_same ok atX
      (List.mem_append_right _ (List.mem_append_right _ other)) rfl
      (a := .var (varRoot vars x)) (b := .var (varRoot vars y)) (y := varRoot vars x)
      (.head _) (by rw [← eq]; exact .head _)

/-- The check of exclusivity gives distinct roots for the variables
passed `mut`, even when other locations are interspersed. -/
theorem exclusiveMut (s : Check.State) (vars : List VarState) (xs : List Name)
    {locs : List PassedLoc} (sub : List.Sublist (xs.map (mutLoc vars)) locs) :
    CheckReads (checkExclusive locs) s (fun _ => (xs.map (varRoot vars)).Nodup) := by
  intro c u out ok
  cases u
  have kept : out = {s with changes := c} := Check.CallInput.exclusive_state locs [] _ _ _ ok
  exact ⟨by rw [kept], exclusiveGo vars ok xs sub⟩

end ScalarCheck

end MojoGrimoire.Soundness
