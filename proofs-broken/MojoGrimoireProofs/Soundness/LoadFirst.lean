import MojoGrimoireProofs.Soundness.ReadOnly

/-!
Reading the operands of an operation, or the arguments of a call, once
every one is evaluated. The reads go in passes by rank, each writing its
value at its operand's index. When every read is read-only, the result
is the list of the values each read gives, whatever the ranks, as long
as each rank is one of the passes.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Interp

theorem loadFirst_read {α β : Type} (rank : α → Nat) (load : α → EvalM β) (g : α → β)
    (xs : List α) (m : Machine) (each : ∀ x ∈ xs, ReadOnly (load x) m (g x))
    (ranks : ∀ x ∈ xs, rank x ≤ 3) :
    ReadOnly (loadFirst rank load xs) m (xs.map g) := by
  unfold loadFirst
  split
  · exact ReadOnly.mapM load g m xs each
  · have final : List.filterMap id (List.foldl (fun s r => fillPass rank g r s xs.zipIdx)
        (xs.toArray.map fun _ => none) [0, 1, 2, 3]).toList = xs.map g := by
      have each : ∀ i : Nat, (List.foldl (fun s r => fillPass rank g r s xs.zipIdx)
          (xs.toArray.map fun _ => none) [0, 1, 2, 3]).toList[i]? = (xs.map fun x => some (g x))[i]? := by
        intro i
        simp only [List.foldl_cons, List.foldl_nil, Array.getElem?_toList, fillPass_get,
          fillPass_size, Array.size_map, List.size_toArray, Nat.zero_le, ite_true, Nat.sub_zero,
          List.getElem?_map]
        cases hi : xs[i]? with
        | none => simp [hi]
        | some x =>
          have mem : x ∈ xs := List.mem_of_getElem? hi
          have lt : i < xs.length := (List.getElem?_eq_some_iff.mp hi).1
          have r := ranks x mem
          rcases (by omega : rank x = 0 ∨ rank x = 1 ∨ rank x = 2 ∨ rank x = 3) with h | h | h | h <;> simp [h, lt]
      rw [List.ext_getElem? each]
      simp [List.filterMap_map]
    dsimp only
    refine ReadOnly.bind (ReadOnly.forIn [0, 1, 2, 3] _ _ (fun r out => fillPass rank g r out xs.zipIdx) m
      fun r _ out => ?_) (final ▸ ReadOnly.pure _ m)
    · refine ReadOnly.bind (ReadOnly.forIn xs.zipIdx out _
        (fun p out => if (rank p.1 == r) = true then out.set! p.2 (some (g p.1)) else out) m
        fun p mem out => ?_) (ReadOnly.pure _ m)
      obtain ⟨x, i⟩ := p
      have hx : x ∈ xs := List.fst_mem_of_mem_zipIdx mem
      dsimp only
      split
      · exact (each x hx).bind (ReadOnly.pure _ m)
      · exact ReadOnly.pure _ m

end MojoGrimoire.Soundness
