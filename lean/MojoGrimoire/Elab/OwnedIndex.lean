import MojoGrimoire.Elab.MustMembers

/-!
Select a few slots in the order of destruction without walking the list
of all the slots a body owns (#971). An occurrence has its own position,
even if the same place occurs twice. Store positions in decreasing order
so that adding the temporaries of a subscript only prepends entries.

The work count includes a visit to each character of a root, each edge
examined on the way down and back up, and each entry examined in a
bucket or merged by position. As for suffix writes, one place comparison
counts as one test, regardless of the depth of the place.
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

local instance : LawfulBEq Place := {eq_of_beq := (Place.beq_iff _ _).mp, rfl := (Place.beq_iff _ _).mpr rfl}

namespace OwnedIndex

/-- A trie on root names. Each node holds the occurrences of places
whose name ends here, and an ordered list of edges by character code. -/
inductive Roots where
  | node (slots : List (Place × Nat)) (edges : List (Nat × Roots))

namespace Roots

/-- A missing edge leads to an empty subtree. -/
def child (k : Nat) : List (Nat × Roots) → Counted Roots
  | [] => ⟨.node [] [], 0⟩
  | (j, t) :: more =>
    if k = j then ⟨t, 1⟩
    else if k < j then ⟨.node [] [], 1⟩
    else
      let tail := child k more
      ⟨tail.value, tail.work + 1⟩

/-- Replace a subtree, inserting its edge in order if absent. -/
def update (k : Nat) (t : Roots) : List (Nat × Roots) → Counted (List (Nat × Roots))
  | [] => ⟨[(k, t)], 0⟩
  | (j, v) :: more =>
    if k = j then ⟨(k, t) :: more, 1⟩
    else if k < j then ⟨(k, t) :: (j, v) :: more, 1⟩
    else
      let tail := update k t more
      ⟨(j, v) :: tail.value, tail.work + 1⟩

theorem child_update (k i : Nat) (t : Roots) (edges : List (Nat × Roots)) :
    (child i (update k t edges).value).value = if i = k then t else (child i edges).value := by
  induction edges with
  | nil => simp only [update, child]; grind
  | cons pair more ih =>
    obtain ⟨j, v⟩ := pair
    simp only [update]
    split
    · simp only [child]; grind
    · split <;> simp only [child] <;> grind

/-- Find the bucket of the entire name, including when that name is
itself a prefix of another. -/
def bucket (t : Roots) : List Char → Counted (List (Place × Nat))
  | [] => match t with | .node slots _ => ⟨slots, 1⟩
  | c :: rest =>
    let .node _ edges := t
    let next := child c.toNat edges
    let found := next.value.bucket rest
    ⟨found.value, next.work + found.work + 1⟩

/-- Add one occurrence to the front of its bucket. -/
def put (t : Roots) (e : Place × Nat) : List Char → Counted Roots
  | [] => match t with | .node slots edges => ⟨.node (e :: slots) edges, 1⟩
  | c :: rest =>
    let .node slots edges := t
    let next := child c.toNat edges
    let branch := next.value.put e rest
    let changed := update c.toNat branch.value edges
    ⟨.node slots changed.value, next.work + branch.work + changed.work + 1⟩

theorem bucket_put (t : Roots) (e : Place × Nat) (key query : List Char) :
    ((t.put e key).value.bucket query).value =
      if query = key then e :: (t.bucket query).value else (t.bucket query).value := by
  induction key generalizing t query with
  | nil => cases t <;> cases query <;> simp [put, bucket]
  | cons c rest ih =>
    cases t with
    | node slots edges =>
      cases query with
      | nil => rfl
      | cons d ds =>
        have same : d.toNat = c.toNat ↔ d = c := Char.toNat_inj
        simp only [put, bucket, child_update, same, List.cons.injEq]
        by_cases h : d = c
        · subst d; simp [ih]
        · simp [h]

end Roots

end OwnedIndex

/-- An index of all occurrences and the position of the next slot. -/
structure OwnedIndex where
  roots : OwnedIndex.Roots
  size : Nat

namespace OwnedIndex

/-- Find just the occurrences of the exact place. Different subscripts
and transfers can have the same root and field path. -/
def matchesOf (idx : OwnedIndex) (p : Place) : Counted (List (Place × Nat)) :=
  let bucket := idx.roots.bucket (rootOf p).toList
  let hits := Counted.filter (fun e => ⟨e.1 == p, 0⟩) bucket.value
  ⟨hits.value, bucket.work + hits.work⟩

/-- The size and every exact lookup agree with the numbered slots. -/
def Correct (idx : OwnedIndex) (owned : List Place) : Prop :=
  idx.size = owned.length ∧ ∀ p,
    (idx.matchesOf p).value = owned.zipIdx.reverse.filter (fun e => e.1 == p)

/-- Add slots in order after the last position. -/
def append (idx : OwnedIndex) : List Place → Counted OwnedIndex
  | [] => ⟨idx, 0⟩
  | p :: rest =>
    let added := idx.roots.put (p, idx.size) (rootOf p).toList
    let tail := append ⟨added.value, idx.size + 1⟩ rest
    ⟨tail.value, added.work + tail.work + 1⟩

theorem Correct.append {idx : OwnedIndex} {owned : List Place} (h : idx.Correct owned)
    (ps : List Place) : (idx.append ps).value.Correct (owned ++ ps) := by
  induction ps generalizing idx owned with
  | nil => simpa [OwnedIndex.append] using h
  | cons p rest ih =>
    rw [show owned ++ p :: rest = (owned ++ [p]) ++ rest by simp]
    simp only [OwnedIndex.append]
    apply ih
    refine ⟨by simp [h.1], fun q => ?_⟩
    have old := h.2 q
    simp only [matchesOf, Counted.filter_value] at old
    simp only [matchesOf, Counted.filter_value, Roots.bucket_put, List.zipIdx_append,
      Nat.zero_add, List.zipIdx_cons, List.zipIdx_nil, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.filter_cons, h.1]
    by_cases same : p = q
    · subst q; simp [old]
    · split <;> simp [same, old]

/-- Number all slots once, from the first to die to the last. -/
def build (owned : List Place) : Counted OwnedIndex :=
  append ⟨.node [] [], 0⟩ owned

theorem build_correct (owned : List Place) : (build owned).value.Correct owned := by
  have empty (cs : List Char) : (Roots.bucket (.node [] []) cs).value = [] := by
    induction cs <;> simp_all [Roots.bucket, Roots.child]
  have h : Correct ⟨.node [] [], 0⟩ [] := ⟨rfl, fun p => by simp [matchesOf, empty, Counted.filter]⟩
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
def positions (idx : OwnedIndex) : List Place → Counted (List (Place × Nat))
  | [] => ⟨[], 0⟩
  | [p] =>
    let hits := idx.matchesOf p
    ⟨hits.value, hits.work + 1⟩
  | p :: q :: rest =>
    let ps := p :: q :: rest
    let n := ps.length
    let left := idx.positions (ps.take (n / 2))
    let right := idx.positions (ps.drop (n / 2))
    let joined := merge left.value right.value
    ⟨joined.value, left.work + right.work + joined.work + n + 2 * (n / 2)⟩
termination_by ps => ps.length
decreasing_by all_goals simp; omega

variable {idx : OwnedIndex} {owned : List Place}

theorem Correct.positions (h : idx.Correct owned) (ps : List Place) :
    (idx.positions ps).value = owned.zipIdx.reverse.filter (fun e => ps.contains e.1) := by
  have ordered : owned.zipIdx.reverse.Pairwise (fun a b => a.2 > b.2) := by
    rw [List.pairwise_reverse, List.pairwise_iff_getElem]
    intro i j hi hj lt
    simpa [List.getElem_zipIdx] using lt
  fun_induction OwnedIndex.positions idx ps with
  | case1 => simp
  | case2 p =>
    rw [h.2]
    congr 1
    funext x
    simp
  | case3 p q rest ps n l r joined left right =>
    simp only [joined, l, r, left, right, merge_filter _ _ _ ordered]
    congr 1
    funext x
    rw [← List.contains_append, List.take_append_drop]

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

/-- Read the requested places in the order of the owned slots. -/
def select (idx : OwnedIndex) (wanted : List Place) : Counted (List Place) :=
  let hits := idx.positions wanted
  let result := restore hits.value
  ⟨result.value, hits.work + result.work⟩

theorem Correct.select (h : idx.Correct owned) (wanted : List Place) :
    (idx.select wanted).value = owned.filter wanted.contains := by
  simp only [OwnedIndex.select, restore_value, h.positions, List.filter_reverse,
    List.map_reverse, List.reverse_reverse]
  exact (List.filter_map (l := owned.zipIdx) (f := Prod.fst) (p := wanted.contains)).symm.trans
    (by rw [List.zipIdx_map_fst])

theorem select_build (owned wanted : List Place) :
    ((build owned).value.select wanted).value = owned.filter wanted.contains :=
  (build_correct owned).select wanted

/-- Membership stops at the first exact occurrence in the bucket. -/
def contains (idx : OwnedIndex) (p : Place) : Counted Bool :=
  let bucket := idx.roots.bucket (rootOf p).toList
  let hit := Counted.any (fun e => ⟨e.1 == p, 0⟩) bucket.value
  ⟨hit.value, bucket.work + hit.work⟩

theorem Correct.contains (h : idx.Correct owned) (p : Place) :
    (idx.contains p).value = owned.contains p := by
  have lookup := h.2 p
  simp only [matchesOf, Counted.filter_value] at lookup
  have existsHit (xs : List (Place × Nat)) :
      xs.any (fun e => e.1 == p) = true ↔ ∃ e ∈ xs.filter (fun e => e.1 == p), True := by
    simp [List.any_eq_true]
  apply Bool.eq_iff_iff.mpr
  simp only [OwnedIndex.contains, Counted.any_value]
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

/-- Omit the parts held by another selected slot. Count the search for
each such enclosing slot and the construction of each drop. -/
def emit (ps : List Place) (ifPresent : Place → Bool) : Counted (List Stmt) :=
  let outer := Counted.filter (fun q =>
    let holder := Counted.any (fun p => ⟨belowPlace p q, 0⟩) ps
    ⟨!holder.value, holder.work⟩) ps
  let out := statements ifPresent outer.value
  ⟨out.value, outer.work + out.work⟩

/-- The selected drops, including any that depend on the slot still
holding a value. -/
def drops (idx : OwnedIndex) (wanted : List Place) (ifPresent : Place → Bool := fun _ => false) :
    Counted (List Stmt) :=
  let chosen := idx.select wanted
  let out := emit chosen.value ifPresent
  ⟨out.value, chosen.work + out.work⟩

theorem Correct.drops (h : idx.Correct owned) (wanted : List Place) (ifPresent : Place → Bool) :
    (idx.drops wanted ifPresent).value = Elab.drops owned wanted ifPresent := by
  simp only [OwnedIndex.drops, h.select, emit, statements_value, Counted.filter_value, Counted.any_value,
    Elab.drops, outerOnly]

end OwnedIndex
end MojoGrimoire.Elab
