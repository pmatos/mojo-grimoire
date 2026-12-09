import MojoGrimoire.Check.Exit

/-!
Facts about the lists of parts in a variable's record: what marking a
part uninitialized, joining two lists and taking a union keep, which
parts a list then has at or above a given part, and when no part of a list
lies on the way to or below a given part.

They serve the invariant of `MojoGrimoire.Check.PartsLinked`.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Two parts are apart when neither is at or above the other. -/
def Apart (a b : Path) : Prop := ¬ a <+: b ∧ ¬ b <+: a

/-- `isPrefixOf` is false exactly when the list is not a prefix. -/
theorem isPrefixOf_eq_false_iff {a b : Path} : a.isPrefixOf b = false ↔ ¬ a <+: b := by
  rw [← List.isPrefixOf_iff_prefix, Bool.not_eq_true]

/-- A part is in the union of two lists exactly when it is in one of them. -/
theorem mem_union {a b : List Path} {x : Path} : x ∈ union a b ↔ x ∈ a ∨ x ∈ b := by
  simp only [union, List.mem_append, List.mem_filter, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not]
  constructor
  · rintro (mem | ⟨mem, _⟩)
    · exact Or.inl mem
    · exact Or.inr mem
  · rintro (mem | mem)
    · exact Or.inl mem
    · by_cases already : x ∈ a
      · exact Or.inl already
      · exact Or.inr ⟨mem, already⟩

/-- A part is not initialized exactly when a part of the list is at, above
or below it. -/
theorem initialized_eq_false_iff {us : List Path} {q : Path} :
    initialized us q = false ↔ ∃ u ∈ us, u <+: q ∨ q <+: u := by
  simp only [initialized, List.all_eq_false, Bool.not_eq_true', Bool.not_eq_false,
    Bool.or_eq_true, List.isPrefixOf_iff_prefix]

/-- Marking a part uninitialized adds at most that part. -/
theorem mem_uninitialize {us : List Path} {q x : Path} (mem : x ∈ uninitialize us q) :
    x = q ∨ x ∈ us := by
  unfold uninitialize at mem
  split at mem
  · exact Or.inr mem
  · rcases List.mem_cons.mp mem with rfl | mem
    · exact Or.inl rfl
    · exact Or.inr (List.mem_filter.mp mem).1

/-- The parts at or above a part, once another part is marked
uninitialized: the earlier ones, or the marked part. -/
theorem prefix_uninitialize {us : List Path} {p q : Path} :
    (∃ u ∈ uninitialize us p, u <+: q) ↔ (∃ u ∈ us, u <+: q) ∨ p <+: q := by
  unfold uninitialize
  split
  · rename_i covered
    obtain ⟨parent, mem, up⟩ := List.any_eq_true.mp covered
    refine ⟨Or.inl, ?_⟩
    rintro (old | fresh)
    · exact old
    · exact ⟨parent, mem, (List.isPrefixOf_iff_prefix.mp up).trans fresh⟩
  · constructor
    · rintro ⟨u, member, up⟩
      rcases List.mem_cons.mp member with rfl | mem
      · exact Or.inr up
      · exact Or.inl ⟨u, (List.mem_filter.mp mem).1, up⟩
    · rintro (⟨u, mem, up⟩ | fresh)
      · by_cases covers : p <+: u
        · exact ⟨p, .head _, covers.trans up⟩
        · have apart : p.isPrefixOf u = false :=
            Bool.eq_false_iff.mpr (fun related => covers (List.isPrefixOf_iff_prefix.mp related))
          exact ⟨u, .tail _ (List.mem_filter.mpr ⟨mem, by simp [apart]⟩), up⟩
      · exact ⟨p, .head _, fresh⟩

/-- The parts at or above a part after a join: those of either list. -/
theorem prefix_join (left right : List Path) (q : Path) :
    (∃ u ∈ joinUninit left right, u <+: q) ↔
      (∃ u ∈ left, u <+: q) ∨ (∃ u ∈ right, u <+: q) := by
  induction right generalizing left with
  | nil => simp [joinUninit]
  | cons p rest ih =>
    change (∃ u ∈ joinUninit (uninitialize left p) rest, u <+: q) ↔ _
    rw [ih, prefix_uninitialize]
    simp [List.mem_cons, or_and_right, exists_or, or_assoc]

/-- A join keeps only parts of its two lists. -/
theorem mem_joinUninit {left right : List Path} {x : Path} (mem : x ∈ joinUninit left right) :
    x ∈ left ∨ x ∈ right := by
  induction right generalizing left with
  | nil => exact Or.inl mem
  | cons p rest ih =>
    rcases ih (left := uninitialize left p) mem with mem | mem
    · rcases mem_uninitialize mem with rfl | mem
      · exact Or.inr (.head _)
      · exact Or.inl mem
    · exact Or.inr (.tail _ mem)

/-- Each part of the left list has a part at or above it after a join. -/
theorem joinUninit_covers_left {left right : List Path} {x : Path} (mem : x ∈ left) :
    ∃ y ∈ joinUninit left right, y <+: x :=
  (prefix_join left right x).mpr (Or.inl ⟨x, mem, List.prefix_refl _⟩)

/-- Each part of the right list has a part at or above it after a join. -/
theorem joinUninit_covers_right {left right : List Path} {x : Path} (mem : x ∈ right) :
    ∃ y ∈ joinUninit left right, y <+: x :=
  (prefix_join left right x).mpr (Or.inr ⟨x, mem, List.prefix_refl _⟩)

/-- Marking a part uninitialized keeps the parts of a list apart. -/
theorem uninitialize_apart {us : List Path} (apart : us.Pairwise Apart) (q : Path) :
    (uninitialize us q).Pairwise Apart := by
  unfold uninitialize
  split
  · exact apart
  · rename_i covered
    refine List.Pairwise.cons (fun u mem => ⟨?_, ?_⟩) (apart.filter _)
    · intro below
      have := (List.mem_filter.mp mem).2
      simp [List.isPrefixOf_iff_prefix.mpr below] at this
    · intro up
      exact covered (List.any_eq_true.mpr
        ⟨u, (List.mem_filter.mp mem).1, List.isPrefixOf_iff_prefix.mpr up⟩)

/-- A join keeps the parts of its left list apart. -/
theorem joinUninit_apart {left : List Path} (apart : left.Pairwise Apart) (right : List Path) :
    (joinUninit left right).Pairwise Apart := by
  induction right generalizing left with
  | nil => exact apart
  | cons p rest ih => exact ih (uninitialize_apart apart p)

/-- Two parts that are apart part ways at a common part: past it, one goes
on with a field and the other with a different one. -/
theorem apart_split : ∀ {a b : Path}, ¬ a <+: b → ¬ b <+: a →
    ∃ c f g ra rb, f ≠ g ∧ a = c ++ f :: ra ∧ b = c ++ g :: rb
  | [], _, notab, _ => absurd (List.nil_prefix) notab
  | _ :: _, [], _, notba => absurd (List.nil_prefix) notba
  | f :: ra, g :: rb, notab, notba => by
    by_cases same : f = g
    · subst same
      obtain ⟨c, f', g', ra', rb', ne, rfl, rfl⟩ :=
        apart_split (fun pre => notab ((List.prefix_cons_inj _).mpr pre))
          (fun pre => notba ((List.prefix_cons_inj _).mpr pre))
      exact ⟨f :: c, f', g', ra', rb', ne, rfl, rfl⟩
    · exact ⟨[], f, g, ra, rb, same, rfl, rfl⟩

end MojoGrimoire.Check
