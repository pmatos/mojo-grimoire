import MojoGrimoire.Core.Names

/-!
A result with the work of finding it (#971). The work is the number of list
cells inspected, those of nested searches included. A comparison of two
places or names, or the test of one expression, at one cell counts as one
inspection, whatever its size. So the count does not depend on the machine,
and unlike a count of allocations it sees a search that builds nothing.
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core

/-- A result and the work of finding it. -/
structure Counted (α : Type) where
  value : α
  work : Nat

namespace Counted
variable {α : Type}

/-- Search through the first match, charging the test at each cell visited. -/
def any (test : α → Counted Bool) : List α → Counted Bool
  | [] => ⟨false, 0⟩
  | x :: xs =>
    let hit := test x
    if hit.value then ⟨true, hit.work + 1⟩ else
      let tail := any test xs
      ⟨tail.value, hit.work + 1 + tail.work⟩

theorem any_value (test : α → Counted Bool) (xs : List α) :
    (any test xs).value = xs.any (fun x => (test x).value) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : (test x).value <;> simp [any, h, ih]

/-- Search for a member. -/
def contains [BEq α] (xs : List α) (x : α) : Counted Bool :=
  any (fun y => ⟨x == y, 0⟩) xs

theorem contains_value [BEq α] (xs : List α) (x : α) : (contains xs x).value = xs.contains x := by
  simp only [contains, any_value, List.contains_eq_any_beq]

/-- Search for a name among bindings. -/
def bound (xs : List (Name × α)) (x : Name) : Counted Bool :=
  any (fun y => ⟨x == y.1, 0⟩) xs

theorem bound_value (xs : List (Name × α)) (x : Name) :
    (bound xs x).value = (xs.lookup x).isSome := by
  simp only [bound, any_value]
  induction xs with
  | nil => rfl
  | cons y ys ih => cases h : x == y.1 <;> simp [List.lookup, h, ih]

/-- Keep each match, charging the test at every cell. -/
def filter (test : α → Counted Bool) : List α → Counted (List α)
  | [] => ⟨[], 0⟩
  | x :: xs =>
    let hit := test x
    let tail := filter test xs
    ⟨if hit.value then x :: tail.value else tail.value, hit.work + 1 + tail.work⟩

theorem filter_value (test : α → Counted Bool) (xs : List α) :
    (filter test xs).value = xs.filter (fun x => (test x).value) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [filter, List.filter_cons, ih]

/-- Prepend the first list, visiting only its cells. -/
def prepend (ys : List α) : List α → Counted (List α)
  | [] => ⟨ys, 0⟩
  | x :: xs =>
    let tail := prepend ys xs
    ⟨x :: tail.value, tail.work + 1⟩

theorem prepend_value (ys xs : List α) : (prepend ys xs).value = xs ++ ys := by
  induction xs <;> simp_all [prepend]

/-- Keep what is not in `known`, charging the search for each. -/
def outside [BEq α] (known xs : List α) : Counted (List α) :=
  filter (fun x =>
    let hit := contains known x
    ⟨!hit.value, hit.work⟩) xs

theorem outside_value [BEq α] (known xs : List α) :
    (outside known xs).value = xs.filter (!known.contains ·) := by
  simp only [outside, filter_value, contains_value]

end Counted

end MojoGrimoire.Elab
