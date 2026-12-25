import MojoGrimoireProofs.Soundness.ValuePath

/-!
The parts of a value, named by paths of fields and elements, when one of
them is replaced. The replaced part is the new one, and every part that is
neither inside it nor around it stays the same. A part that holds
something can be replaced. What is left of a value that was taken out
holds nothing, and what holds nothing cannot be read.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Interp

mutual
/-- What is left of a value taken out of its place holds nothing. -/
theorem blank_empty : (v : Value) → v.blank.empty = true
  | .int _ | .intLit _ | .num _ | .bool _ | .string _ | .error _ | .list .. | .none | .uninit
  | .listIter .. | .view .. | .fn _ | .pointer _ => rfl
  | .struct s [] => rfl
  | .struct s (x :: fs) => by
    simp [Value.blank, Value.blankFields, Value.empty, Value.emptyFields, blank_empty x.2,
      blankFields_empty fs]

theorem blankFields_empty : (fs : List (Name × Value)) → Value.emptyFields (Value.blankFields fs) = true
  | [] => rfl
  | x :: fs => by
    simp [Value.blankFields, Value.emptyFields, blank_empty x.2, blankFields_empty fs]
end

/-- A value that holds nothing cannot be read. -/
theorem empty_unreadable : (v : Value) → v.empty = true → v.initialized = false
  | .uninit, _ => rfl
  | .struct s (x :: fs), h => by
    simp only [Value.empty, Value.emptyFields, List.isEmpty_cons, Bool.not_false, Bool.true_and,
      Bool.and_eq_true] at h
    simp [Value.initialized, Value.initializedFields, empty_unreadable x.2 h.1]
  | .struct s [], h | .int _, h | .intLit _, h | .num _, h | .bool _, h | .string _, h | .error _, h | .list .., h
  | .none, h | .listIter .., h | .view .., h | .fn _, h => by
    simp [Value.empty] at h

/-- A value that can be read holds something. -/
theorem initialized_present {v : Value} (h : v.initialized = true) : v.empty = false := by
  cases e : v.empty with
  | false => rfl
  | true => rw [empty_unreadable v e] at h; cases h

mutual
/-- A value that can be read has no part that was taken away. -/
theorem initialized_settled : (v : Value) → v.initialized = true → v.settled = true
  | .uninit, h => by simp [Value.initialized] at h
  | .struct s fs, h => by
    simp only [Value.settled, initializedFields_settled fs h, Bool.or_true]
  | .list .., h => h
  | .int _, _ | .intLit _, _ | .num _, _ | .bool _, _ | .string _, _ | .error _, _
  | .none, _ | .listIter .., _ | .view .., _ | .fn _, _ | .pointer _, _ => rfl

theorem initializedFields_settled : (fs : List (Name × Value)) → Value.initializedFields fs = true →
    Value.settledFields fs = true
  | [], _ => rfl
  | x :: fs, h => by
    simp only [Value.initializedFields, Bool.and_eq_true] at h
    simp only [Value.settledFields, initialized_settled x.2 h.1, initializedFields_settled fs h.2, Bool.and_self]
end

/-- Looking up a field once the fields named `f` hold `new`. -/
theorem lookup_replace (f g : Name) (new : Value) (fs : List (Name × Value)) :
    (fs.map fun x => if x.1 = f then (x.1, new) else (x.1, x.2)).lookup g =
      if g = f then (fs.lookup g).map fun _ => new else fs.lookup g := by
  induction fs with
  | nil => simp
  | cons x fs ih =>
    rw [List.map_cons]
    by_cases hf : x.1 = f <;> by_cases hg : g = x.1
    · simp [List.lookup, hf, hg]
    · have hg' : g ≠ f := hf ▸ hg
      simp only [hf, ite_true, List.lookup, beq_eq_false_iff_ne.mpr hg', ih, hg', ite_false]
    · simp [List.lookup, hf, hg]
    · simp only [hf, ite_false, List.lookup, beq_eq_false_iff_ne.mpr hg, ih]

/-- Two paths part ways: neither leads to a part of what the other leads to. -/
def Diverge (p q : List Step) : Prop := ¬ p <+: q ∧ ¬ q <+: p

theorem Diverge.symm {p q : List Step} (h : Diverge p q) : Diverge q p := ⟨h.2, h.1⟩

theorem Diverge.tail {a : Step} {p q : List Step} (h : Diverge (a :: p) (a :: q)) : Diverge p q :=
  ⟨fun le => h.1 (List.cons_prefix_cons.mpr ⟨rfl, le⟩), fun le => h.2 (List.cons_prefix_cons.mpr ⟨rfl, le⟩)⟩

/-- Each step of the path selects a field. A list keeps its elements
narrowed, and a write of its length does not store the value written, so
only a part below fields alone reads back exactly as it was written. -/
def FieldsOnly (path : List Step) : Prop := ∀ s ∈ path, ∃ f, s = .field f

theorem FieldsOnly.map (path : List Name) : FieldsOnly (path.map Step.field) := by
  intro s mem
  obtain ⟨f, -, rfl⟩ := List.mem_map.mp mem
  exact ⟨f, rfl⟩

theorem FieldsOnly.append {p q : List Step} (hp : FieldsOnly p) (hq : FieldsOnly q) : FieldsOnly (p ++ q) := by
  intro s mem
  exact (List.mem_append.mp mem).elim (hp s) (hq s)

theorem FieldsOnly.tail {s : Step} {p : List Step} (h : FieldsOnly (s :: p)) : FieldsOnly p :=
  fun t mem => h t (.tail _ mem)

/-- The part that was replaced is the new one. -/
theorem get_set (w : Value) : ∀ (path : List Step) {v v' : Value}, FieldsOnly path → v.put path w = some v' →
    v'.part path = some w
  | [], v, v', _, h => by simp only [Value.put, Option.some.injEq] at h; subst h; rfl
  | step :: rest, v, v', only, h => by
    obtain ⟨f, rfl⟩ := only step (.head _)
    cases v <;> simp only [Value.put, Option.bind_eq_bind, Option.bind_eq_some_iff, reduceCtorEq,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨old, found, new, set, rfl⟩ := h
    simp [Value.part, lookup_replace, found, get_set w rest only.tail set]

/-- Replacing a part keeps every part that is not in it and does not hold it. -/
theorem get_set_apart (w : Value) : ∀ (p q : List Step) {v v' : Value}, FieldsOnly p → Diverge p q →
    v.put p w = some v' → v'.part q = v.part q
  | [], q, _, _, _, apart, _ => absurd (List.nil_prefix) apart.1
  | _ :: _, [], _, _, _, apart, _ => absurd (List.nil_prefix) apart.2
  | step :: p, b :: q, v, v', only, apart, h => by
    obtain ⟨f, rfl⟩ := only step (.head _)
    cases v <;> simp only [Value.put, Option.bind_eq_bind, Option.bind_eq_some_iff, reduceCtorEq,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨old, found, new, set, rfl⟩ := h
    cases b with
    | elem j => rfl
    | listLength t => rfl
    | bytes w => rfl
    | field g =>
      by_cases eq : g = f
      · subst eq
        simp [Value.part, lookup_replace, found, get_set_apart w p q only.tail apart.tail set]
      · simp [Value.part, lookup_replace, eq]

/-- Of two values put in the same part, the second one stays. -/
theorem set_set (a b : Value) : ∀ (path : List Step) {v v' : Value}, FieldsOnly path → v.put path a = some v' →
    v'.put path b = v.put path b
  | [], _, _, _, _ => rfl
  | step :: rest, v, v', only, h => by
    obtain ⟨f, rfl⟩ := only step (.head _)
    cases v <;> simp only [Value.put, Option.bind_eq_bind, Option.bind_eq_some_iff, reduceCtorEq,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨old, found, new, set, rfl⟩ := h
    have again := set_set a b rest only.tail set
    simp [Value.put, lookup_replace, found, again]
    refine congrArg (Option.bind _) (funext fun last => ?_)
    refine congrArg (fun fs => some (Value.struct _ fs)) (List.map_congr_left fun x _ => ?_)
    by_cases eq : x.1 = f <;> simp [eq]

/-- A part that holds something can be replaced. -/
theorem set_of_get (w : Value) : ∀ (path : List Step) {v u : Value}, FieldsOnly path → v.part path = some u →
    u ≠ .uninit → ∃ v', v.put path w = some v'
  | [], v, u, _, _, _ => ⟨w, rfl⟩
  | step :: rest, v, u, only, h, present => by
    obtain ⟨f, rfl⟩ := only step (.head _)
    cases v <;> simp only [Value.part, reduceCtorEq] at h
    case uninit => exact absurd (Value.part_uninit h) present
    case struct s fs =>
      obtain ⟨old, found, part⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨new, set⟩ := set_of_get w rest only.tail part present
      exact ⟨_, by simp [Value.put, found, set]; rfl⟩

end MojoGrimoire.Soundness
