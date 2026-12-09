import MojoGrimoire.Check.HoldsAll
import MojoGrimoire.Check.PartLists
import MojoGrimoire.Check.Params

/-!
An invariant of the record of a variable that links its uninitialized
parts, the parts that may hold a value and its pieces, the parts built
from their fields.

A part `c` strictly above an uninitialized part `u` is not uninitialized
itself, so something split it: `c` was built from its fields, and is a
piece, or a part between `c` and `u` was moved out. A part strictly above
a part that may hold a value was split the same way, or the parts that may
hold a value hold all of it again. Only the parts from depth `start` down
count, as in `cannotEnd`: 1 for the `self` of `__deinit__`, 0 otherwise.
The record also keeps apart its uninitialized parts, and its parts that may
hold a value, covers the whole
variable with its uninitialized parts and its parts that may hold a value,
and names by each part that may hold a value a path along the fields of
the variable's type.

The invariant is what `cannotEnd` needs to be monotone under joins
(`MojoGrimoire.Check.EndJoin`): the join of two records may fold an
uninitialized part and a part that may hold a value into the same
ancestor, and only a piece or a move then shows that the variable was
partly built. Without it the implication fails: a record with `[[]]`
uninitialized and `[["first"]]` held, and no pieces, may not end, but its
join with a record that holds the whole variable may.

Each declaration and each parameter starts with a record that has it
(`PartsLinked.declared`, `paramState_linked`), and so does a hidden
variable once a value is stored in it (`PartsLinked.refilled`); and joins
keep it, those of an `if` and those of a loop (`PartsLinked.join`,
`PartsLinked.joinMay`). Transfers and assignments keep it too
(`PartsLinked.moved` and `PartsLinked.assigned`, in
`MojoGrimoire.Check.PartsLinkedMove` and `MojoGrimoire.Check.PartsLinkedAssign`).
A reference bound with `ref` has an empty record and no parts of its own,
and the `out self` of a method that is not `__init__` is never built
(`outSelfState`): neither has the invariant, and no rule changes their
records. These are facts about each step of the checking of a body; the
statement induction over whole bodies belongs to the drops proof of #34
step 5 and to #35 step 3, which use them.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The invariant of the record `v` of a variable, counting the parts from
depth `start` down. -/
structure PartsLinked (prog : Program) (start : Nat) (v : VarState) : Prop where
  /-- No uninitialized part is at or above another. -/
  apart : v.uninit.Pairwise Apart
  /-- No part that may hold a value is at or above another. -/
  heldApart : v.held.Pairwise Apart
  /-- The uninitialized parts and those that may hold a value cover the
  variable. -/
  covered : holdsAll prog v.ty (v.uninit ++ v.held) [] = true
  /-- Each part that may hold a value is a path along fields. -/
  valid : ∀ h ∈ v.held, ValidPath prog v.ty h
  /-- A part above an uninitialized part is a piece, or a part between them
  was moved out. -/
  uninitSplit : ∀ u ∈ v.uninit, ∀ c, c <+: u → c ≠ u → start ≤ c.length →
    c ∈ v.pieces ∨ ∃ m ∈ v.moved, c <+: m ∧ m <+: u ∧ start < m.length
  /-- A part above a part that may hold a value is a piece, or a part below
  it was moved out, or the parts that may hold a value hold all of it. -/
  heldSplit : ∀ h ∈ v.held, ∀ c, c <+: h → c ≠ h → start ≤ c.length →
    c ∈ v.pieces ∨ (∃ m ∈ v.moved, c <+: m ∧ start < m.length) ∨
      holdsAll prog v.ty v.held c = true

/-- A record that holds the whole variable, with nothing moved, touched or
built, has the invariant. -/
theorem PartsLinked.whole (prog : Program) (start : Nat) (x : Name) (t : Ty) (a : Access) :
    PartsLinked prog start ⟨x, t, a, [], [], [[]], [], []⟩ where
  apart := List.Pairwise.nil
  heldApart := List.pairwise_singleton _ _
  covered := holdsAll_of_prefix (List.mem_singleton_self _) (List.prefix_refl _)
  valid h mem := by
    rw [List.mem_singleton.mp mem]
    intro c f pre
    simp at pre
  uninitSplit _ mem := by simp at mem
  heldSplit h mem c pre ne := by
    rw [List.mem_singleton.mp mem] at pre ne
    exact absurd (List.prefix_nil.mp pre) ne

/-- A record of a variable wholly uninitialized, with nothing moved,
held, touched or built, has the invariant. -/
theorem PartsLinked.blank (prog : Program) (start : Nat) (x : Name) (t : Ty) (a : Access) :
    PartsLinked prog start ⟨x, t, a, [[]], [], [], [], []⟩ where
  apart := List.pairwise_singleton _ _
  heldApart := List.Pairwise.nil
  covered := holdsAll_of_prefix (List.mem_singleton_self _) (List.prefix_refl _)
  valid _ mem := by simp at mem
  uninitSplit u mem c pre ne := by
    rw [List.mem_singleton.mp mem] at pre ne
    exact absurd (List.prefix_nil.mp pre) ne
  heldSplit _ mem := by simp at mem

/-- A declaration, with a value or without one, starts a record that has
the invariant. -/
theorem PartsLinked.declared (prog : Program) (start : Nat) (x : Name) (t : Ty) (init : Option Expr) :
    PartsLinked prog start ⟨x, t, .owned, if init.isSome then [] else [[]], [],
      if init.isSome then [[]] else [], [], []⟩ := by
  cases init
  · exact PartsLinked.blank ..
  · exact PartsLinked.whole ..

/-- Storing a value in a hidden variable, which then holds all of it with
nothing moved, touched or built, leaves a record that has the invariant. -/
theorem PartsLinked.refilled (prog : Program) (start : Nat) (v : VarState) :
    PartsLinked prog start { v with uninit := [], moved := [], held := [[]], touched := [], pieces := [] } :=
  PartsLinked.whole prog start v.name v.ty v.access

/-- Each parameter enters a body with a record that has the invariant. -/
theorem paramState_linked (prog : Program) (start : Nat) (prm : Param) :
    PartsLinked prog start (paramState prm) := by
  cases c : prm.conv <;> simp only [paramState, c] <;>
    first | exact PartsLinked.whole .. | exact PartsLinked.blank ..

/-- The join of two records of a variable, as after an `if`, has the
invariant when both have it. -/
theorem PartsLinked.join {prog : Program} {start : Nat} {v w : VarState}
    (left : PartsLinked prog start v) (right : PartsLinked prog start w) (ty : w.ty = v.ty) :
    PartsLinked prog start { joinMay v w with uninit := joinUninit v.uninit w.uninit } where
  apart := joinUninit_apart left.apart _
  heldApart := joinUninit_apart left.heldApart _
  covered := by
    refine holdsAll_mono left.covered fun x mem _ => ?_
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨y, my, up⟩ := joinUninit_covers_left (right := w.uninit) mem
      exact ⟨y, List.mem_append_left _ my, up⟩
    · obtain ⟨y, my, up⟩ := joinUninit_covers_left (right := w.held) mem
      exact ⟨y, List.mem_append_right _ my, up⟩
  valid h mem := by
    rcases mem_joinUninit mem with mem | mem
    · exact left.valid h mem
    · exact ty ▸ right.valid h mem
  uninitSplit u mem c pre ne deep := by
    simp only [joinMay]
    rcases mem_joinUninit mem with mem | mem
    · rcases left.uninitSplit u mem c pre ne deep with piece | ⟨m, mm, rest⟩
      · exact Or.inl (mem_union.mpr (Or.inl piece))
      · exact Or.inr ⟨m, mem_union.mpr (Or.inl mm), rest⟩
    · rcases right.uninitSplit u mem c pre ne deep with piece | ⟨m, mm, rest⟩
      · exact Or.inl (mem_union.mpr (Or.inr piece))
      · exact Or.inr ⟨m, mem_union.mpr (Or.inr mm), rest⟩
  heldSplit h mem c pre ne deep := by
    simp only [joinMay]
    rcases mem_joinUninit mem with mem | mem
    · rcases left.heldSplit h mem c pre ne deep with piece | ⟨m, mm, rest⟩ | all
      · exact Or.inl (mem_union.mpr (Or.inl piece))
      · exact Or.inr (Or.inl ⟨m, mem_union.mpr (Or.inl mm), rest⟩)
      · exact Or.inr (Or.inr (holdsAll_mono all fun x mx _ => joinUninit_covers_left mx))
    · rcases right.heldSplit h mem c pre ne deep with piece | ⟨m, mm, rest⟩ | all
      · exact Or.inl (mem_union.mpr (Or.inr piece))
      · exact Or.inr (Or.inl ⟨m, mem_union.mpr (Or.inr mm), rest⟩)
      · rw [ty] at all
        exact Or.inr (Or.inr (holdsAll_mono all fun x mx _ => joinUninit_covers_right mx))

/-- The record that a loop joins, keeping the uninitialized parts of the
left one, has the invariant when both records have it. -/
theorem PartsLinked.joinMay {prog : Program} {start : Nat} {v w : VarState}
    (left : PartsLinked prog start v) (right : PartsLinked prog start w) (ty : w.ty = v.ty) :
    PartsLinked prog start (joinMay v w) where
  apart := left.apart
  heldApart := joinUninit_apart left.heldApart _
  covered := by
    refine holdsAll_mono left.covered fun x mem _ => ?_
    rcases List.mem_append.mp mem with mem | mem
    · exact ⟨x, List.mem_append_left _ mem, List.prefix_refl _⟩
    · obtain ⟨y, my, up⟩ := joinUninit_covers_left (right := w.held) mem
      exact ⟨y, List.mem_append_right _ my, up⟩
  valid h mem := by
    rcases mem_joinUninit mem with mem | mem
    · exact left.valid h mem
    · exact ty ▸ right.valid h mem
  uninitSplit u mem c pre ne deep := by
    rcases left.uninitSplit u mem c pre ne deep with piece | ⟨m, mm, rest⟩
    · exact Or.inl (mem_union.mpr (Or.inl piece))
    · exact Or.inr ⟨m, mem_union.mpr (Or.inl mm), rest⟩
  heldSplit h mem c pre ne deep := by
    rcases mem_joinUninit mem with mem | mem
    · rcases left.heldSplit h mem c pre ne deep with piece | ⟨m, mm, rest⟩ | all
      · exact Or.inl (mem_union.mpr (Or.inl piece))
      · exact Or.inr (Or.inl ⟨m, mem_union.mpr (Or.inl mm), rest⟩)
      · exact Or.inr (Or.inr (holdsAll_mono all fun x mx _ => joinUninit_covers_left mx))
    · rcases right.heldSplit h mem c pre ne deep with piece | ⟨m, mm, rest⟩ | all
      · exact Or.inl (mem_union.mpr (Or.inr piece))
      · exact Or.inr (Or.inl ⟨m, mem_union.mpr (Or.inr mm), rest⟩)
      · rw [ty] at all
        exact Or.inr (Or.inr (holdsAll_mono all fun x mx _ => joinUninit_covers_right mx))

end MojoGrimoire.Check
