import MojoGrimoire.Interp.Value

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
  | .int _ | .intLit _ | .bool _ | .list _ | .none | .uninit | .fn _ => rfl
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
  | .struct s [], h | .int _, h | .intLit _, h | .bool _, h | .list _, h | .none, h => by
    simp [Value.empty] at h

/-- A value that can be read holds something. -/
theorem initialized_present {v : Value} (h : v.initialized = true) : v.empty = false := by
  cases e : v.empty with
  | false => rfl
  | true => rw [empty_unreadable v e] at h; cases h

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

/-- The part that was replaced is the new one. -/
theorem get_set (w : Value) : ∀ (path : List Step) {v v' : Value}, v.set path w = some v' →
    v'.get path = some w
  | [], v, v', h => by simp only [Value.set, Option.some.injEq] at h; subst h; rfl
  | .field f :: rest, v, v', h => by
    cases v <;> simp only [Value.set, Option.bind_eq_bind, Option.bind_eq_some_iff, reduceCtorEq,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨old, found, new, set, rfl⟩ := h
    simp [Value.get, lookup_replace, found, get_set w rest set]
  | .elem i :: rest, v, v', h => by
    cases v <;> simp only [Value.set, Option.bind_eq_bind, Option.bind_eq_some_iff, reduceCtorEq,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨old, found, new, set, rfl⟩ := h
    have lt := (List.getElem?_eq_some_iff.mp found).choose
    simp [Value.get, lt, get_set w rest set]

/-- Replacing a part keeps every part that is not in it and does not hold it. -/
theorem get_set_apart (w : Value) : ∀ (p q : List Step) {v v' : Value}, Diverge p q →
    v.set p w = some v' → v'.get q = v.get q
  | [], q, _, _, apart, _ => absurd (List.nil_prefix) apart.1
  | _ :: _, [], _, _, apart, _ => absurd (List.nil_prefix) apart.2
  | .field f :: p, b :: q, v, v', apart, h => by
    cases v <;> simp only [Value.set, Option.bind_eq_bind, Option.bind_eq_some_iff, reduceCtorEq,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨old, found, new, set, rfl⟩ := h
    cases b with
    | elem j => rfl
    | field g =>
      by_cases eq : g = f
      · subst eq
        simp [Value.get, lookup_replace, found, get_set_apart w p q apart.tail set]
      · simp [Value.get, lookup_replace, eq]
  | .elem i :: p, b :: q, v, v', apart, h => by
    cases v <;> simp only [Value.set, Option.bind_eq_bind, Option.bind_eq_some_iff, reduceCtorEq,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨old, found, new, set, rfl⟩ := h
    cases b with
    | field g => rfl
    | elem j =>
      by_cases eq : i = j
      · subst eq
        have lt := (List.getElem?_eq_some_iff.mp found).choose
        simp [Value.get, lt, get_set_apart w p q apart.tail set]
        simp [List.getElem?_eq_getElem lt] at found
        simp [found]
      · simp [Value.get, List.getElem?_set_ne eq]

/-- A part that holds something can be replaced. -/
theorem set_of_get (w : Value) : ∀ (path : List Step) {v u : Value}, v.get path = some u →
    u ≠ .uninit → ∃ v', v.set path w = some v'
  | [], v, u, _, _ => ⟨w, rfl⟩
  | .field f :: rest, v, u, h, present => by
    cases v <;> simp only [Value.get, Option.some.injEq, reduceCtorEq] at h
    case uninit => exact absurd h.symm present
    case struct s fs =>
      obtain ⟨old, found, part⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨new, set⟩ := set_of_get w rest part present
      exact ⟨_, by simp [Value.set, found, set]; rfl⟩
  | .elem i :: rest, v, u, h, present => by
    cases v <;> simp only [Value.get, Option.some.injEq, reduceCtorEq] at h
    case uninit => exact absurd h.symm present
    case list es =>
      obtain ⟨old, found, part⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨new, set⟩ := set_of_get w rest part present
      exact ⟨_, by simp [Value.set, found, set]; rfl⟩

end MojoGrimoire.Soundness
