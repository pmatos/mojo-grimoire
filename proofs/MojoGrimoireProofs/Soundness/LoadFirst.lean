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

/-- A loop whose body yields, read-only, a state fixed by each element and
the state it is given, as long as that state meets `inv`, which each step
keeps, is read-only and gives the fold of those states. -/
theorem ReadOnly.forInKeeping {α σ : Type} (inv : σ → Prop) (xs : List α) (init : σ) (f : α → σ → EvalM (ForInStep σ))
    (step : α → σ → σ) (m : Machine) (start : inv init)
    (body : ∀ x ∈ xs, ∀ s, inv s → ReadOnly (f x s) m (.yield (step x s)) ∧ inv (step x s)) :
    ReadOnly (ForIn.forIn xs init f) m (xs.foldl (fun s x => step x s) init) := by
  induction xs generalizing init with
  | nil => exact ReadOnly.pure _ m
  | cons x rest ih =>
    rw [List.forIn_cons]
    obtain ⟨first, kept⟩ := body x (.head _) init start
    exact first.bind (ih (step x init) kept fun y hy s => body y (.tail _ hy) s)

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

/-- A fold that keeps the second part of its state folds the first. -/
theorem foldl_fst {α σ τ : Type} (f : σ → α → σ) (t : τ) : ∀ (xs : List α) (s : σ),
    xs.foldl (fun (s : σ × τ) x => (f s.1 x, s.2)) (s, t) = (xs.foldl f s, t)
  | [], _ => rfl
  | x :: xs, s => foldl_fst f t xs (f s x)

/-- Reading each element of a list once, whatever its rank, gives the
values that the reads give, when no read of the first pass is put off. -/
theorem loadFirst_staged {α β : Type} (rank : α → Nat) (load : α → EvalM β) (g : α → β)
    (xs : List α) (m : Machine) (stage : α → EvalM (Option α)) (each : ∀ x ∈ xs, ReadOnly (load x) m (g x))
    (ranks : ∀ x ∈ xs, 1 ≤ rank x ∧ rank x ≤ 3) (now : ∀ x ∈ xs, stage x = pure none) :
    ReadOnly (loadFirst rank load xs (stage := stage)) m (xs.map g) := by
  unfold loadFirst
  split
  · exact ReadOnly.mapM load g m xs each
  · have final : List.filterMap id (List.foldl (fun s r => fillPass rank g r s xs.zipIdx)
        (xs.toArray.map fun _ => none) [1, 2, 3]).toList = xs.map g := by
      have each : ∀ i : Nat, (List.foldl (fun s r => fillPass rank g r s xs.zipIdx)
          (xs.toArray.map fun _ => none) [1, 2, 3]).toList[i]? = (xs.map fun x => some (g x))[i]? := by
        intro i
        simp only [List.foldl_cons, List.foldl_nil, Array.getElem?_toList, fillPass_get,
          fillPass_size, Array.size_map, List.size_toArray, Nat.zero_le, ite_true, Nat.sub_zero,
          List.getElem?_map]
        cases hi : xs[i]? with
        | none => simp [hi]
        | some x =>
          have mem : x ∈ xs := List.mem_of_getElem? hi
          have lt : i < xs.length := (List.getElem?_eq_some_iff.mp hi).1
          obtain ⟨low, high⟩ := ranks x mem
          rcases (by omega : rank x = 1 ∨ rank x = 2 ∨ rank x = 3) with h | h | h <;> simp [h, lt]
      rw [List.ext_getElem? each]
      simp [List.filterMap_map]
    have order : inTurn [] xs.zipIdx = xs.zipIdx := rfl
    simp only [order]
    let waits (s : Array (Option β) × Array (Option α)) : Prop := s.2 = xs.toArray.map fun _ => none
    refine ReadOnly.bind (a := ((List.foldl (fun s r => fillPass rank g r s xs.zipIdx)
      (xs.toArray.map fun _ => none) [1, 2, 3]), xs.toArray.map fun _ => none)) ?_ ?_
    · rw [← foldl_fst (fun s r => fillPass rank g r s xs.zipIdx)]
      refine ReadOnly.forInKeeping waits [1, 2, 3] _ _ (fun r s => (fillPass rank g r s.1 xs.zipIdx, s.2)) m rfl
        fun r _ s wait => ⟨?_, wait⟩
      refine ReadOnly.bind (a := (fillPass rank g r s.1 xs.zipIdx, s.2)) ?_ (ReadOnly.pure _ m)
      unfold fillPass
      rw [← foldl_fst (fun (out : Array (Option β)) (p : α × Nat) => if (rank p.1 == r) = true then out.set! p.2 (some (g p.1)) else out)]
      refine ReadOnly.forInKeeping waits xs.zipIdx _ _
        (fun p s => (if (rank p.1 == r) = true then s.1.set! p.2 (some (g p.1)) else s.1, s.2)) m wait
        fun p mem s wait => ⟨?_, wait⟩
      obtain ⟨x, i⟩ := p
      have hx : x ∈ xs := List.fst_mem_of_mem_zipIdx mem
      have load := (each x hx).bind (f := fun v => pure (ForInStep.yield (s.1.set! i (some v), s.2))) (ReadOnly.pure _ m)
      dsimp only
      by_cases turn : (rank x == r) = true
      · simp only [turn, ite_true]
        by_cases first : (r == 1) = true
        · simp only [first, ite_true, now x hx, pure_bind]
          exact load
        · simp only [first, Bool.false_eq_true, ite_false]
          exact load
      · simp only [turn, Bool.false_eq_true, ite_false]
        by_cases second : (r == 2) = true
        · simp only [second, ite_true]
          split
          · next y held =>
            rw [wait] at held
            simp only [Array.getElem?_map, Option.map_eq_some_iff] at held
            obtain ⟨_, _, bad⟩ := held
            cases bad
          · exact ReadOnly.pure _ m
        · simp only [second, Bool.false_eq_true, ite_false]
          exact ReadOnly.pure _ m
    · dsimp only
      rw [final]
      exact ReadOnly.pure _ m

/-- Reading each element of a list once, whatever its rank, gives the
values that the reads give. -/
theorem loadFirst_read {α β : Type} (rank : α → Nat) (load : α → EvalM β) (g : α → β)
    (xs : List α) (m : Machine) (each : ∀ x ∈ xs, ReadOnly (load x) m (g x))
    (ranks : ∀ x ∈ xs, 1 ≤ rank x ∧ rank x ≤ 3) :
    ReadOnly (loadFirst rank load xs) m (xs.map g) :=
  loadFirst_staged rank load g xs m _ each ranks fun _ _ => rfl

end MojoGrimoire.Soundness
