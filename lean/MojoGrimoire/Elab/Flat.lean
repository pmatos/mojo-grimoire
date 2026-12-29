import MojoGrimoire.Elab.MustMembers
import MojoGrimoire.Elab.MustWrite

/-!
The writes that a statement without a block of its own can observe (#1004).
Only a defined proper part can ask whether the remaining statements replace
it, so only the answers for those parts matter to the statement
(`MojoGrimoire.Elab.LaterWrites`).
-/

namespace MojoGrimoire.Elab.Flat

open MojoGrimoire.Core MojoGrimoire.Check

local instance : LawfulBEq Place :=
  { eq_of_beq := (Place.beq_iff _ _).mp, rfl := (Place.beq_iff _ _).mpr rfl }

/-- A statement without a child block. A child would inherit writes to
parts beyond those defined by the statement itself. -/
def simple : Stmt → Bool
  | .ifElse .. | .whileLoop .. => false
  | _ => true

/-- An initialized variable defines its parts. An assignment can reuse
the writes already found for its summary, unless it is through a reference.
If it writes nothing or just a whole variable, there is no proper part
to retain, so even the reference lookup is unnecessary. -/
def candidates (sl : Slots) (s : Stmt) (own : List Place) : Counted (List Place) :=
  match s with
  | .decl x _ (some _) => Counted.filter (fun q => ⟨(splitPlace q).1 == x, 0⟩) sl.parts
  | .assign p _ =>
    if own.isEmpty || (own.tail.isEmpty && (splitPlace p).2.isEmpty) then ⟨[], 0⟩ else
    let bound := Counted.bound sl.aliases (splitPlace p).1
    ⟨if bound.value then [] else own, bound.work⟩
  | _ => ⟨[], 0⟩

theorem candidates_cover (sl : Slots) (s : Stmt) (q : Place)
    (hq : q ∈ defs sl s) (part : (splitPlace q).2.isEmpty = false) :
    q ∈ (candidates sl s (OpenMust.stmt sl s).value).value := by
  cases s with
  | decl x t e =>
    cases e <;> simp only [defs, List.not_mem_nil, List.mem_cons] at hq
    rcases hq with rfl | h
    · contradiction
    · simpa only [candidates, Counted.filter_value, Slots.partsUnder] using h
  | assign p e =>
    simp only [defs, OpenMust.slot_value] at hq
    cases hb : (sl.aliases.lookup (splitPlace p).1).isSome <;>
      cases hs : (OpenMust.slot sl p).value <;> simp [hb, hs] at hq
    have need : ((sl.defines p).tail.isEmpty && (splitPlace p).2.isEmpty) = false := by
      simp only [Slots.defines, List.mem_cons] at hq
      rcases hq with rfl | mem
      · simp [part]
      · simp only [Slots.defines, List.tail_cons, List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem mem),
          Bool.false_and]
    simp only [Slots.defines, List.tail_cons] at need
    simpa only [candidates, Counted.bound_value, hb, OpenMust.stmt, OpenMust.assignment, hs,
      Counted.filter_value, Slots.defines, List.isEmpty_cons, List.tail_cons, need, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte] using hq
  | _ => simp [defs] at hq

end MojoGrimoire.Elab.Flat
