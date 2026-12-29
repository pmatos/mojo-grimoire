import MojoGrimoire.Core.Equality
import MojoGrimoire.Elab.Live
import MojoGrimoire.Elab.OwnedPaths

/-!
Select a few slots in the order of destruction without walking the list
of all the slots a body owns (#971). An occurrence has its own position,
even if the same place occurs twice. Store positions in decreasing order
so that adding the temporaries of a subscript only prepends entries.

Build once with `build owned`. Use `idx.select wanted` for exact places
and `idx.under parents` for all slots strictly below any parent. Both
return slots in their original order. Use `idx.contains p` for membership
and `idx.extend temps` for a subscript's local union. Apply the corresponding
`Correct` theorem to `build_correct owned` or to an earlier extension.

The work count includes place steps, retained fields, UTF-8 bytes and
digits, each edge examined on the way down and back up, and each entry in a
bucket or merged by position. As for suffix writes, one place comparison
counts as one test, regardless of the depth of the place.
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

local instance : LawfulBEq Place := {eq_of_beq := (Place.beq_iff _ _).mp, rfl := (Place.beq_iff _ _).mpr rfl}

/-- An index of all occurrences and the position of the next slot. -/
structure OwnedIndex where
  roots : OwnedIndex.Roots
  size : Nat

namespace OwnedIndex

/-- Find just the occurrences of the exact place. Different subscripts
and transfers can have the same root and field path. -/
def matchesOf (idx : OwnedIndex) (p : Place) : Counted (List (Place × Nat)) :=
  let k := countKey p
  let bucket := idx.roots.bucket false k.value
  let hits := Counted.filter (fun e => ⟨e.1 == p, 0⟩) bucket.value
  ⟨hits.value, k.work + bucket.work + hits.work⟩

/-- Exact and strict descendant queries agree with the numbered slots. -/
def Correct (idx : OwnedIndex) (owned : List Place) : Prop :=
  idx.size = owned.length ∧ ∀ p,
    (idx.matchesOf p).value = owned.zipIdx.reverse.filter (fun e => e.1 == p) ∧
    (idx.roots.bucket true (key p)).value = owned.zipIdx.reverse.filter (fun e => belowPlace p e.1)

/-- Add slots in order after the last position. -/
def append (idx : OwnedIndex) : List Place → Counted OwnedIndex
  | [] => ⟨idx, 0⟩
  | p :: rest =>
    let k := countKey p
    let added := idx.roots.put (p, idx.size) k.value
    let tail := append ⟨added.value, idx.size + 1⟩ rest
    ⟨tail.value, k.work + added.work + tail.work + 1⟩

theorem Correct.append {idx : OwnedIndex} {owned : List Place} (h : idx.Correct owned)
    (ps : List Place) : (idx.append ps).value.Correct (owned ++ ps) := by
  induction ps generalizing idx owned with
  | nil => simpa [OwnedIndex.append] using h
  | cons p rest ih =>
    rw [show owned ++ p :: rest = (owned ++ [p]) ++ rest by simp]
    simp only [OwnedIndex.append, countKey_value]
    apply ih
    refine ⟨by simp [h.1], fun q => ?_⟩
    obtain ⟨old, below⟩ := h.2 q
    simp only [matchesOf, countKey_value, Counted.filter_value] at old
    simp only [List.zipIdx_append,
      Nat.zero_add, List.zipIdx_cons, List.zipIdx_nil, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.filter_cons, h.1]
    constructor
    case right => simp only [Roots.bucket_put, ite_true, key_below, below]
    simp only [matchesOf, countKey_value, Counted.filter_value, Roots.bucket_put,
      Bool.false_eq_true, ite_false]
    by_cases same : p = q
    · subst q; simp [old]
    · split <;> simp [same, old]

/-- Number all slots once, from the first to die to the last. -/
def build (owned : List Place) : Counted OwnedIndex :=
  append ⟨.node [] [] [], 0⟩ owned

theorem build_correct (owned : List Place) : (build owned).value.Correct owned := by
  have h : Correct ⟨.node [] [] [], 0⟩ [] :=
    ⟨rfl, fun p => by simp [matchesOf, Roots.bucket_empty, Counted.filter]⟩
  exact h.append owned

/-- Merge positions from newest to oldest. A position requested twice
appears only once. Equal places at distinct positions both survive. -/
def merge : List (Place × Nat) → List (Place × Nat) → Counted (List (Place × Nat))
  | [], ys => ⟨ys, 0⟩
  | xs, [] => ⟨xs, 0⟩
  | x :: xs, y :: ys =>
    if x.2 > y.2 then
      let tail := merge xs (y :: ys)
      ⟨x :: tail.value, tail.work + 1⟩
    else if y.2 > x.2 then
      let tail := merge (x :: xs) ys
      ⟨y :: tail.value, tail.work + 2⟩
    else
      let tail := merge xs ys
      ⟨x :: tail.value, tail.work + 2⟩
termination_by xs ys => xs.length + ys.length

theorem merge_filter (xs : List (Place × Nat)) (f g : Place × Nat → Bool)
    (ordered : xs.Pairwise (fun a b => a.2 > b.2)) :
    (merge (xs.filter f) (xs.filter g)).value = xs.filter (fun x => f x || g x) := by
  have rightNil (ys : List (Place × Nat)) : (merge ys []).value = ys := by
    cases ys <;> simp only [merge]
  induction xs with
  | nil => simp [merge]
  | cons x xs ih =>
    obtain ⟨first, sorted⟩ := List.pairwise_cons.mp ordered
    specialize ih sorted
    have head (h : Place × Nat → Bool) (y ys) (eq : xs.filter h = y :: ys) : x.2 > y.2 :=
      first y (List.mem_filter.mp (by rw [eq]; exact List.mem_cons_self)).1
    cases hf : f x <;> cases hg : g x <;> simp only [List.filter_cons, hf, hg, Bool.false_or,
      Bool.true_or, Bool.false_eq_true, ite_false, ite_true]
    · exact ih
    · cases h : xs.filter f with
      | nil => rw [h] at ih; simp only [merge] at ih ⊢; rw [ih]
      | cons y ys =>
        have lt := head f y ys h
        rw [h] at ih
        rw [merge, ite_eq_right (Nat.not_lt_of_ge (Nat.le_of_lt lt)), ite_eq_left lt]
        rw [← ih]
    · cases h : xs.filter g with
      | nil => rw [h, rightNil] at ih; rw [rightNil, ih]
      | cons y ys =>
        rw [h] at ih
        rw [merge, ite_eq_left (head g y ys h), ← ih]
    · rw [merge]; simp [ih]

/-- Merge halves of the requests, so a position participates in at most
one merge per level per request. Charge the length scan and both walks
to the split. -/
def positions (idx : OwnedIndex) (strict : Bool) : List Place → Counted (List (Place × Nat))
  | [] => ⟨[], 0⟩
  | [p] =>
    let hits := if strict then
      let k := countKey p
      let parts := idx.roots.bucket true k.value
      ⟨parts.value, k.work + parts.work⟩
    else idx.matchesOf p
    ⟨hits.value, hits.work + 1⟩
  | p :: q :: rest =>
    let ps := p :: q :: rest
    let n := ps.length
    let left := idx.positions strict (ps.take (n / 2))
    let right := idx.positions strict (ps.drop (n / 2))
    let joined := merge left.value right.value
    ⟨joined.value, left.work + right.work + joined.work + n + 2 * (n / 2)⟩
termination_by ps => ps.length
decreasing_by all_goals simp; omega

variable {idx : OwnedIndex} {owned : List Place}

theorem Correct.positions (h : idx.Correct owned) (strict : Bool) (ps : List Place) :
    (idx.positions strict ps).value = owned.zipIdx.reverse.filter fun e =>
      ps.any fun p => if strict then belowPlace p e.1 else e.1 == p := by
  have ordered : owned.zipIdx.reverse.Pairwise (fun a b => a.2 > b.2) := by
    rw [List.pairwise_reverse, List.pairwise_iff_getElem]
    intro i j hi hj lt
    simpa [List.getElem_zipIdx] using lt
  fun_induction OwnedIndex.positions idx strict ps with
  | case1 => simp
  | case2 p hits =>
    cases strict
    · simpa [hits] using (h.2 p).1
    · simpa [hits, countKey_value] using (h.2 p).2
  | case3 p q rest ps n l r joined left right =>
    simp only [joined, l, r, left, right, merge_filter _ _ _ ordered]
    congr 1
    funext x
    rw [← List.any_append, List.take_append_drop]

/-- Restore the order of destruction and forget the positions.
Count each entry while prepending it to the result. -/
def restore (xs : List (Place × Nat)) : Counted (List Place) :=
  xs.foldl (fun r x => ⟨x.1 :: r.value, r.work + 1⟩) ⟨[], 0⟩

theorem restore_value (xs : List (Place × Nat)) :
    (restore xs).value = (xs.map Prod.fst).reverse := by
  have go (r : Counted (List Place)) :
      (xs.foldl (fun r x => ⟨x.1 :: r.value, r.work + 1⟩) r).value =
        (xs.map Prod.fst).reverse ++ r.value := by
    induction xs generalizing r <;> simp_all
  simp [restore, go]

/-- Read either exact matches or strict descendants in destruction order. -/
def collect (idx : OwnedIndex) (strict : Bool) (wanted : List Place) : Counted (List Place) :=
  let hits := idx.positions strict wanted
  let result := restore hits.value
  ⟨result.value, hits.work + result.work⟩

theorem Correct.collect (h : idx.Correct owned) (strict : Bool) (wanted : List Place) :
    (idx.collect strict wanted).value = owned.filter fun q =>
      wanted.any fun p => if strict then belowPlace p q else q == p := by
  simp only [OwnedIndex.collect, restore_value, h.positions, List.filter_reverse,
    List.map_reverse, List.reverse_reverse]
  exact (List.filter_map (l := owned.zipIdx) (f := Prod.fst)
    (p := fun q => wanted.any fun p => if strict then belowPlace p q else q == p)).symm.trans
    (by rw [List.zipIdx_map_fst])

/-- Remember the last request at each path while walking backwards.
For parts any request there suffices. For exact matches skip only an
equal request. Inspect just the head, even for many distinct subscripts. -/
def distinctPaths (strict : Bool) : List Place → Counted (Roots × List Place)
  | [] => ⟨(.node [] [] [], []), 0⟩
  | p :: ps =>
    let tail := distinctPaths strict ps
    let k := countKey p
    let seen := tail.value.1.bucket false k.value
    let added := tail.value.1.put (p, 0) k.value
    let same := seen.value.head?.any fun e => strict || e.1 == p
    let requests := if same then tail.value.2 else p :: tail.value.2
    ⟨(added.value, requests), tail.work + k.work + seen.work + added.work + 2⟩

theorem distinctPaths_seen (strict : Bool) (ps : List Place) (k : Path) (e : Place × Nat)
    (h : e ∈ ((distinctPaths strict ps).value.1.bucket false k).value) :
    e.1 ∈ ps ∧ k = key e.1 := by
  induction ps with
  | nil => simp [distinctPaths, Roots.bucket_empty] at h
  | cons p ps ih =>
    simp only [distinctPaths, countKey_value, Roots.bucket_put, Bool.false_eq_true, ite_false,
      beq_iff_eq] at h
    by_cases hk : k = key p
    · rw [ite_eq_left hk] at h
      rcases List.mem_cons.mp h with rfl | old
      · exact ⟨List.mem_cons_self, hk⟩
      · exact ⟨List.mem_cons_of_mem _ (ih old).1, (ih old).2⟩
    · simp only [hk, ite_false] at h
      exact ⟨List.mem_cons_of_mem _ (ih h).1, (ih h).2⟩

theorem distinctPaths_any (strict : Bool) (ps : List Place) (q : Place) :
    (distinctPaths strict ps).value.2.any (fun p => if strict then belowPlace p q else q == p) =
      ps.any (fun p => if strict then belowPlace p q else q == p) := by
  let test := fun p => if strict then belowPlace p q else q == p
  change (distinctPaths strict ps).value.2.any test = ps.any test
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [distinctPaths, countKey_value, List.any_cons]
    by_cases h : (((distinctPaths strict ps).value.1.bucket false (key p)).value.head?.any
        fun e => strict || e.1 == p) = true
    · simp only [h, ite_true, ih]
      obtain ⟨e, head, hit⟩ := (Option.any_eq_true _ _).mp h
      obtain ⟨hr, same⟩ := distinctPaths_seen strict ps (key p) e (List.mem_of_mem_head? head)
      have eq : test p = test e.1 := by
        by_cases yes : strict = true
        · simp only [test, yes, ite_true, ← key_below, same]
        · have he : e.1 = p := by simpa [yes] using hit
          rw [he]
      cases hp : test p with
      | false => simp
      | true =>
        have yes : ps.any test = true := List.any_eq_true.mpr ⟨e.1, hr, eq.symm.trans hp⟩
        simp [yes]
    · simp only [h, Bool.false_eq_true, ite_false, List.any_cons, ih]

/-- At most two requests need no auxiliary tree. -/
def request (idx : OwnedIndex) (strict : Bool) (ps : List Place) : Counted (List Place) :=
  if ps matches _ :: _ :: _ :: _ then
    let requests := distinctPaths strict ps
    let parts := idx.collect strict requests.value.2
    ⟨parts.value, requests.work + parts.work⟩
  else idx.collect strict ps

theorem Correct.request (h : idx.Correct owned) (strict : Bool) (ps : List Place) :
    (idx.request strict ps).value = owned.filter fun q =>
      ps.any fun p => if strict then belowPlace p q else q == p := by
  unfold OwnedIndex.request
  split <;> simp only [h.collect, ite_true, distinctPaths_any, Bool.false_eq_true, ite_false]

/-- Request exact occurrences, testing the whole place at its path. -/
def select (idx : OwnedIndex) := idx.request false

theorem Correct.select (h : idx.Correct owned) (wanted : List Place) :
    (idx.select wanted).value = owned.filter wanted.contains := by
  simp only [OwnedIndex.select, h.request, Bool.false_eq_true, ite_false]
  congr 1
  funext q
  exact List.contains_eq_any_beq.symm

/-- Request held parts. Even overlapping parents select a position just once. -/
def under (idx : OwnedIndex) := idx.request true

theorem Correct.under (h : idx.Correct owned) (parents : List Place) :
    (idx.under parents).value = owned.filter fun q => parents.any (belowPlace · q) := by
  simp only [OwnedIndex.under, h.request, ite_true]

theorem select_build (owned wanted : List Place) :
    ((build owned).value.select wanted).value = owned.filter wanted.contains :=
  (build_correct owned).select wanted

/-- Membership stops at the first exact occurrence in the bucket. -/
def contains (idx : OwnedIndex) (p : Place) : Counted Bool :=
  let k := countKey p
  let bucket := idx.roots.bucket false k.value
  let hit := Counted.any (fun e => ⟨e.1 == p, 0⟩) bucket.value
  ⟨hit.value, k.work + bucket.work + hit.work⟩

theorem Correct.contains (h : idx.Correct owned) (p : Place) :
    (idx.contains p).value = owned.contains p := by
  have lookup := (h.2 p).1
  simp only [matchesOf, countKey_value, Counted.filter_value] at lookup
  have existsHit (xs : List (Place × Nat)) :
      xs.any (fun e => e.1 == p) = true ↔ ∃ e ∈ xs.filter (fun e => e.1 == p), True := by
    simp [List.any_eq_true]
  apply Bool.eq_iff_iff.mpr
  simp only [OwnedIndex.contains, countKey_value, Counted.any_value]
  rw [existsHit, lookup, ← existsHit, List.any_reverse]
  rw [List.contains_iff_mem]
  conv => rhs; rw [← List.zipIdx_map_fst 0 owned]
  rw [List.mem_map, List.any_eq_true]
  simp

/-- Temporaries follow the owned slots. Check each against the original
index so that two equal fresh temporaries are both kept. -/
def extend (idx : OwnedIndex) (temps : List Place) : Counted OwnedIndex :=
  let fresh := Counted.filter (fun p =>
    let hit := idx.contains p
    ⟨!hit.value, hit.work⟩) temps
  let result := idx.append fresh.value
  ⟨result.value, fresh.work + result.work⟩

theorem Correct.extend (h : idx.Correct owned) (temps : List Place) :
    (idx.extend temps).value.Correct (union owned temps) := by
  simp only [OwnedIndex.extend, Counted.filter_value, h.contains, union]
  exact h.append _

/-- Make one statement for every outer slot. -/
def statements (ifPresent : Place → Bool) : List Place → Counted (List Stmt)
  | [] => ⟨[], 0⟩
  | p :: ps =>
    let tail := statements ifPresent ps
    let drop := if ifPresent p then Stmt.dropIfPresent p else .drop p
    ⟨drop :: tail.value, tail.work + 1⟩

theorem statements_value (ifPresent : Place → Bool) (ps : List Place) :
    (statements ifPresent ps).value =
      ps.map (fun p => if ifPresent p then Stmt.dropIfPresent p else .drop p) := by
  induction ps <;> simp_all [statements]

/-- An enclosing terminal can come from the appended slots or from
the original tree. Its position and multiplicity do not matter. -/
theorem append_parent (idx : OwnedIndex) (ps : List Place) (q : Place) :
    ((idx.append ps).value.roots.parent (key q)).value =
      (ps.any (belowPlace · q) || (idx.roots.parent (key q)).value) := by
  induction ps generalizing idx with
  | nil => simp [append]
  | cons p ps ih =>
    simp only [append, countKey_value, ih, Roots.parent_put, key_below, List.any_cons]
    simp [Bool.or_assoc, Bool.or_left_comm]

/-- For at most two slots compare paths directly. Charge each place
step and reversal, and allow one visit to each key component per
comparison of the two paths. -/
def holds (p q : Place) : Counted Bool :=
  let a := countKey p
  let b := countKey q
  ⟨a.value != b.value && a.value.isPrefixOf b.value, 2 * (a.work + b.work)⟩

/-- Look only for a terminal at a proper prefix of each selected path.
Keep the original occurrences, including equal paths and duplicates. -/
def outer (ps : List Place) : Counted (List Place) :=
  if ps matches _ :: _ :: _ :: _ then
    let slots := build ps
    let result := Counted.filter (fun q =>
      let k := countKey q
      let hit := slots.value.roots.parent k.value
      ⟨!hit.value, k.work + hit.work⟩) ps
    ⟨result.value, slots.work + result.work⟩
  else
    Counted.filter (fun q =>
      let hit := Counted.any (holds · q) ps
      ⟨!hit.value, hit.work⟩) ps

theorem outer_value (ps : List Place) : (outer ps).value = outerOnly ps := by
  unfold outer outerOnly
  split
  · simp only [Counted.filter_value, countKey_value, build, append_parent,
      Roots.parent_empty, Bool.or_false, ite_true]
  · simp only [Bool.false_eq_true, ite_false, Counted.filter_value, Counted.any_value,
      holds, countKey_value, key_below]

/-- Make drops only for the slots that no selected slot holds. -/
def emit (ps : List Place) (ifPresent : Place → Bool) : Counted (List Stmt) :=
  let chosen := outer ps
  let out := statements ifPresent chosen.value
  ⟨out.value, chosen.work + out.work⟩

/-- The selected drops, including any that depend on the slot still
holding a value. -/
def drops (idx : OwnedIndex) (wanted : List Place) (ifPresent : Place → Bool := fun _ => false) :
    Counted (List Stmt) :=
  let chosen := idx.select wanted
  let out := emit chosen.value ifPresent
  ⟨out.value, chosen.work + out.work⟩

theorem Correct.drops (h : idx.Correct owned) (wanted : List Place) (ifPresent : Place → Bool) :
    (idx.drops wanted ifPresent).value = Elab.drops owned wanted ifPresent := by
  simp only [OwnedIndex.drops, h.select, emit, statements_value, outer_value, Elab.drops]

end OwnedIndex
end MojoGrimoire.Elab
