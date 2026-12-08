import MojoGrimoire.Soundness.ScalarOperand

/-!
The values that the locals of the fragment hold: an `Int`, a `Bool`, or a
list of either, every element complete. Such a value leaves `uninit`
when it is taken out of its cell, and destroying it changes nothing: the
interpreter destroys a list by destroying its elements, and a scalar
needs nothing.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- The type of a local of the fragment: `Int`, `Bool`, or a list of
either. -/
def LocalTy (t : Ty) : Prop := (t = .int ∨ t = .bool) ∨ ∃ u, t = .list u ∧ (u = .int ∨ u = .bool)

/-- A complete value of a local's type: a scalar of a scalar type, or a
list of scalars of its element type. -/
inductive LocalValue : Ty → Value → Prop where
  | scalar {t v} (typed : ScalarValue t v) : LocalValue t v
  | list {u es} (elem : u = .int ∨ u = .bool) (typed : ∀ w ∈ es, ScalarValue u w) :
      LocalValue (.list u) (.list es)

/-- A local of a scalar type holds a scalar. -/
theorem LocalValue.toScalar {t v} (h : LocalValue t v) (scalar : t = .int ∨ t = .bool) :
    ScalarValue t v := by
  cases h with
  | scalar typed => exact typed
  | list => rcases scalar with h | h <;> cases h

/-- A value of a narrowed list is the narrowing of a value of the list. -/
theorem Value.mem_narrowList {v : Value} : ∀ {es : List Value},
    v ∈ Value.narrowList es → ∃ w ∈ es, w.narrow = v := by
  intro es
  induction es with
  | nil => simp [Value.narrowList]
  | cons x xs ih =>
    intro mem
    simp only [Value.narrowList, List.mem_cons] at mem
    rcases mem with rfl | mem
    · exact ⟨x, .head _, rfl⟩
    · obtain ⟨w, hw, eq⟩ := ih mem
      exact ⟨w, .tail _ hw, eq⟩

/-- A list's scalar elements stay scalar when they narrow. -/
theorem ScalarValues.narrowList {u es} (typed : ∀ w ∈ es, ScalarValue u w) :
    ∀ w ∈ Value.narrowList es, ScalarValue u w := by
  intro w mem
  induction es with
  | nil => simp [Value.narrowList] at mem
  | cons x xs ih =>
    simp [Value.narrowList] at mem
    rcases mem with rfl | mem
    · exact (typed x (.head _)).narrow
    · exact ih (fun z hz => typed z (.tail _ hz)) mem

/-- A local's value stays one of its type when its integer literals
narrow. -/
theorem LocalValue.narrow {t v} (h : LocalValue t v) : LocalValue t v.narrow := by
  cases h with
  | scalar typed => exact .scalar typed.narrow
  | list elem typed => exact .list elem (ScalarValues.narrowList typed)

/-- A local's value is of a local's type. -/
theorem LocalValue.ty {t v} (h : LocalValue t v) : LocalTy t := by
  cases h with
  | scalar typed => cases typed <;> simp [LocalTy]
  | list elem => exact .inr ⟨_, rfl, elem⟩

/-- A value of a local's type is no scalar of another type. -/
theorem LocalValue.scalarTy {t u v} (h : LocalValue t v) (typed : ScalarValue u v) : t = u := by
  cases h with
  | scalar old => exact ScalarValue.unique old typed
  | list => cases typed

/-- What a local's value leaves when it is taken out of its cell. -/
theorem LocalValue.blank {t v} (h : LocalValue t v) : v.blank = .uninit := by
  cases h with
  | scalar typed => cases typed <;> rfl
  | list => rfl

/-- Destroying the scalars of a list, one by one, changes nothing. -/
theorem destroyScalars {u : Ty} (prog : Program) (fuel : Nat) (m : Machine) :
    ∀ es : List Value, (∀ w ∈ es, ScalarValue u w) → ReadOnly (es.forM (destroy prog fuel)) m ()
  | [], _ => ReadOnly.pure _ _
  | w :: es, typed => by
    rw [List.forM]
    exact (destroyScalar (typed w (.head _)) prog fuel m).bind
      (destroyScalars prog fuel m es fun x mem => typed x (.tail _ mem))

/-- Destroying a local's value changes nothing, and may exhaust the fuel
or the depth. -/
theorem destroyLocal {t v} (h : LocalValue t v) (prog : Program) (fuel : Nat) (m : Machine) :
    ReadOnly (destroy prog fuel v) m () := by
  cases h with
  | scalar typed => exact destroyScalar typed prog fuel m
  | list _ typed =>
    cases fuel with
    | zero => exact ReadOnly.out _ _
    | succ n => exact (destroyScalars prog n m _ typed).nested 3

end MojoGrimoire.Soundness
