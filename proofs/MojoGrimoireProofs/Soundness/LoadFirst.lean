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

/-- A loop whose body yields, read-only, a state fixed by each element and
the state it is given, is read-only and gives the fold of those states. -/
theorem ReadOnly.forIn {α σ : Type} (xs : List α) (init : σ) (f : α → σ → EvalM (ForInStep σ))
    (step : α → σ → σ) (m : Machine) (body : ∀ x ∈ xs, ∀ s, ReadOnly (f x s) m (.yield (step x s))) :
    ReadOnly (forIn xs init f) m (xs.foldl (fun s x => step x s) init) := by
  induction xs generalizing init with
  | nil => exact ReadOnly.pure _ m
  | cons x rest ih =>
    rw [List.forIn_cons]
    exact (body x (.head _) init).bind (ih (step x init) fun y hy s => body y (.tail _ hy) s)

/-- Mapping a read-only computation over a list is read-only. -/
theorem ReadOnly.mapM {α β : Type} (load : α → EvalM β) (g : α → β) (m : Machine) :
    ∀ xs : List α, (∀ x ∈ xs, ReadOnly (load x) m (g x)) → ReadOnly (xs.mapM load) m (xs.map g)
  | [], _ => ReadOnly.pure _ m
  | x :: rest, each => by
    rw [List.mapM_cons]
    exact (each x (.head _)).bind ((ReadOnly.mapM load g m rest fun y hy => each y (.tail _ hy)).bind
      (ReadOnly.pure _ m))

/-- One pass of `loadFirst` over the elements `ps` with their indices:
each of rank `r` has its value, `g`, written at its index. -/
def fillPass {α β : Type} (rank : α → Nat) (g : α → β) (r : Nat) (out : Array (Option β))
    (ps : List (α × Nat)) : Array (Option β) :=
  ps.foldl (fun out p => if (rank p.1 == r) = true then out.set! p.2 (some (g p.1)) else out) out

/-- A pass keeps the size of the array it fills. -/
theorem fillPass_size {α β : Type} (rank : α → Nat) (g : α → β) (r : Nat) :
    ∀ (ps : List (α × Nat)) (out : Array (Option β)), (fillPass rank g r out ps).size = out.size
  | [], _ => rfl
  | p :: ps, out => by
    unfold fillPass
    rw [List.foldl_cons]
    refine (fillPass_size rank g r ps _).trans ?_
    split <;> simp

/-- After a pass over the elements of `xs` indexed from `k`, an index
`i` holds the value of the element there when its rank is `r`, and what it
held before otherwise. -/
theorem fillPass_get {α β : Type} (rank : α → Nat) (g : α → β) (r : Nat) :
    ∀ (xs : List α) (k : Nat) (out : Array (Option β)) (i : Nat),
      (fillPass rank g r out (xs.zipIdx k))[i]? =
        if k ≤ i then
          match xs[i - k]? with
          | some x => if rank x = r ∧ i < out.size then some (some (g x)) else out[i]?
          | none => out[i]?
        else out[i]?
  | [], k, out, i => by
    simp only [List.zipIdx_nil, fillPass, List.foldl_nil, List.getElem?_nil]
    split <;> rfl
  | x :: xs, k, out, i => by
    have step := fillPass_get rank g r xs (k + 1)
      (if (rank x == r) = true then out.set! k (some (g x)) else out) i
    simp only [List.zipIdx_cons, fillPass, List.foldl_cons] at step ⊢
    rw [step]
    by_cases here : i = k
    · subst here
      have no : ¬ i + 1 ≤ i := by omega
      by_cases hs : i < out.size
      · by_cases hr : rank x = r <;> simp [no, hr, hs]
      · by_cases hr : rank x = r <;> simp [no, hr, hs]
    · by_cases lt : k < i
      · have pos : i - k = (i - (k + 1)) + 1 := by omega
        have ne : k ≠ i := Ne.symm here
        simp only [show k + 1 ≤ i from lt, show k ≤ i from Nat.le_of_lt lt, ite_true, pos,
          List.getElem?_cons_succ]
        split <;> by_cases hr : rank x = r <;> simp [hr, ne]
      · have ge : ¬ k + 1 ≤ i := by omega
        have ge' : ¬ k ≤ i := by omega
        have ne : k ≠ i := Ne.symm here
        by_cases hr : rank x = r <;> simp [ge, ge', hr, ne]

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
