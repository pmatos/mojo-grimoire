import MojoGrimoire.Elab.Slots
import MojoGrimoire.Elab.Counted

/-!
Keys of owned slots (#971). Compute the path and whether a further
field belongs to it together. In particular, numeric fields of an unpacked
tuple must never cause a second traversal of the place.
-/

namespace MojoGrimoire.Elab.OwnedIndex

open MojoGrimoire.Core MojoGrimoire.Check

/-- The fields seen so far, in reverse, with the root and whether the
path already goes through an element. -/
structure Spine where
  root : Name
  fields : Path
  indexed : Bool

/-- Inspect each place constructor once. Charge a retained field also
for its visit in the final reversal. -/
def spine : Place → Counted Spine
  | .var x | .deref x _ => ⟨⟨x, [], false⟩, 1⟩
  | .transferred p =>
    let s := spine p
    ⟨s.value, s.work + 1⟩
  | .index p _ =>
    let s := spine p
    ⟨{ s.value with indexed := true }, s.work + 1⟩
  | .field p f =>
    let s := spine p
    if s.value.indexed then ⟨s.value, s.work + 1⟩
    else
      let x := s.value.root
      ⟨⟨x, f :: s.value.fields, isElementField f && !movesApart x⟩, s.work + 2⟩

theorem spine_value (p : Place) :
    (spine p).value = ⟨(splitPlace p).1, (splitPlace p).2.reverse, splitPlace.indexed p⟩ := by
  induction p using spine.induct <;>
    simp only [spine, splitPlace, splitPlace.indexed, List.reverse_nil, *]
  all_goals
    split <;> simp_all

/-- Reverse the retained fields once and prepend the variable. -/
def countKey (p : Place) : Counted Path :=
  let s := spine p
  ⟨s.value.root :: s.value.fields.reverse, s.work⟩

def key (p : Place) : Path := (countKey p).value

theorem countKey_value (p : Place) : (countKey p).value = key p := rfl

theorem key_eq (p : Place) : key p = (splitPlace p).1 :: (splitPlace p).2 := by
  simp [key, countKey, spine_value]

theorem key_below (p q : Place) :
    (key p != key q && (key p).isPrefixOf (key q)) = belowPlace p q := by
  rw [key_eq, key_eq]
  unfold belowPlace
  obtain ⟨x, a⟩ := splitPlace p
  obtain ⟨y, b⟩ := splitPlace q
  apply Bool.eq_iff_iff.mpr
  simp only [List.isPrefixOf_cons_cons, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
  grind

/-- Each node stores occurrences at its path and strictly below it,
both in decreasing order of position. Zero ends a component. Each UTF-8
byte uses two hexadecimal digits, each shifted up by one. -/
inductive Roots where
  | node (slots below : List (Place × Nat)) (edges : List (Nat × Roots))

namespace Roots

/-- A missing edge leads to an empty subtree. -/
def child (k : Nat) : List (Nat × Roots) → Counted Roots
  | [] => ⟨.node [] [] [], 0⟩
  | (j, t) :: more =>
    if k = j then ⟨t, 1⟩
    else if k < j then ⟨.node [] [] [], 1⟩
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

/-- At most sixteen digit edges and one terminator, even for many
distinct one-character Unicode names. -/
def digits : List UInt8 → List Nat
  | [] => []
  | b :: bs => b.toNat / 16 :: b.toNat % 16 :: digits bs

theorem digits_inj {xs ys : List UInt8} (h : digits xs = digits ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [digits]
  | cons x xs ih =>
    cases ys with
    | nil => simp [digits] at h
    | cons y ys =>
      simp only [digits, List.cons.injEq] at h
      have eq : x = y := UInt8.toNat_inj.mp (by omega)
      rw [eq, ih h.2.2]

def code (name : Name) : List Nat := digits name.toByteArray.data.toList

theorem code_inj {x y : Name} : code x = code y ↔ x = y := by
  refine ⟨fun h => ?_, fun h => congrArg code h⟩
  exact String.toByteArray_inj.mp (ByteArray.ext (Array.toList_inj.mp (digits_inj h)))

/-- Follow one name through its end marker. -/
def follow (edges : List (Nat × Roots)) : List Nat → Counted Roots
  | [] =>
    let next := child 0 edges
    ⟨next.value, next.work + 1⟩
  | c :: cs =>
    let next := child (c + 1) edges
    let .node _ _ more := next.value
    let result := follow more cs
    ⟨result.value, next.work + result.work + 1⟩

/-- Set the subtree at the end of one name, keeping all other names,
including both shorter and longer ones with the same beginning. -/
def replace (edges : List (Nat × Roots)) (v : Roots) : List Nat → Counted (List (Nat × Roots))
  | [] =>
    let changed := update 0 v edges
    ⟨changed.value, changed.work + 1⟩
  | c :: cs =>
    let next := child (c + 1) edges
    let .node slots below more := next.value
    let rest := replace more v cs
    let changed := update (c + 1) (.node slots below rest.value) edges
    ⟨changed.value, next.work + rest.work + changed.work + 1⟩

theorem follow_replace (edges : List (Nat × Roots)) (v : Roots) (key query : List Nat) :
    (follow (replace edges v key).value query).value =
      if query = key then v else (follow edges query).value := by
  induction key generalizing edges query with
  | nil =>
    cases query with
    | nil => simp [replace, follow, child_update]
    | cons d ds =>
      cases h : (child (d + 1) edges).value
      simp [replace, follow, child_update, h]
  | cons c cs ih =>
    cases h : (child (c + 1) edges).value with
    | node slots below more =>
      cases query with
      | nil => simp [replace, h, follow, child_update]
      | cons d ds =>
        by_cases same : d = c
        · subst d; simp [replace, h, follow, child_update, ih]
        · cases hd : (child (d + 1) edges).value
          simp [replace, h, follow, child_update, same, hd]

/-- At the requested path, read either the occurrences there or all
those strictly below it. A single terminal may cover distinct places. -/
def bucket (t : Roots) (strict : Bool) : Path → Counted (List (Place × Nat))
  | [] =>
    let .node slots below _ := t
    ⟨if strict then below else slots, 1⟩
  | name :: rest =>
    let .node _ _ edges := t
    let next := follow edges (code name)
    let found := next.value.bucket strict rest
    ⟨found.value, name.utf8ByteSize + next.work + found.work + 1⟩

/-- Add one occurrence to its terminal and the descendant lists of
all enclosing paths, traversing each name on the way down and back. -/
def put (t : Roots) (e : Place × Nat) : Path → Counted Roots
  | [] =>
    let .node slots below edges := t
    ⟨.node (e :: slots) below edges, 1⟩
  | name :: rest =>
    let .node slots below edges := t
    let cs := code name
    let next := follow edges cs
    let branch := next.value.put e rest
    let changed := replace edges branch.value cs
    ⟨.node slots (e :: below) changed.value, name.utf8ByteSize + next.work + branch.work + changed.work + 1⟩

theorem bucket_put (t : Roots) (e : Place × Nat) (strict : Bool) (key query : Path) :
    ((t.put e key).value.bucket strict query).value =
      if (if strict then query != key && query.isPrefixOf key else query == key)
      then e :: (t.bucket strict query).value else (t.bucket strict query).value := by
  induction key generalizing t query with
  | nil => cases t <;> cases query <;> cases strict <;> simp [put, bucket]
  | cons c rest ih =>
    cases t with
    | node slots below edges =>
      cases query with
      | nil => cases strict <;> simp [put, bucket]
      | cons d ds =>
        simp only [put, bucket, follow_replace, code_inj]
        by_cases same : d = c
        · subst d; simp [ih]
        · simp [same, List.isPrefixOf_cons_cons]

theorem bucket_empty (strict : Bool) (query : Path) :
    (bucket (.node [] [] []) strict query).value = [] := by
  have empty (cs : List Nat) : (follow [] cs).value = .node [] [] [] := by
    induction cs <;> simp_all [follow, child]
  induction query <;> simp_all [bucket]

/-- At each component boundary inspect the terminal only if at least
one component remains. Equal paths never hold one another. -/
def parent (t : Roots) : Path → Counted Bool
  | [] => ⟨false, 1⟩
  | name :: rest =>
    let .node slots _ edges := t
    if slots.isEmpty then
      let next := follow edges (code name)
      let found := next.value.parent rest
      ⟨found.value, name.utf8ByteSize + next.work + found.work + 1⟩
    else ⟨true, 1⟩

theorem parent_put (t : Roots) (e : Place × Nat) (key query : Path) :
    ((t.put e key).value.parent query).value =
      ((key != query && key.isPrefixOf query) || (t.parent query).value) := by
  induction key generalizing t query with
  | nil => cases t <;> cases query <;> simp [put, parent]
  | cons c rest ih =>
    cases t with
    | node slots below edges =>
      cases query with
      | nil => simp [parent]
      | cons d ds =>
        cases slots with
        | cons => simp [put, parent]
        | nil =>
          simp only [put, parent, List.isEmpty_nil, ite_true, follow_replace, code_inj]
          by_cases same : d = c
          · subst d; apply Bool.eq_iff_iff.mpr; simp [ih]
          · simp [same, Ne.symm same, List.isPrefixOf_cons_cons]

theorem parent_empty (query : Path) :
    (parent (.node [] [] []) query).value = false := by
  have empty (cs : List Nat) : (follow [] cs).value = .node [] [] [] := by
    induction cs <;> simp_all [follow, child]
  induction query <;> simp_all [parent]

end Roots

end MojoGrimoire.Elab.OwnedIndex
