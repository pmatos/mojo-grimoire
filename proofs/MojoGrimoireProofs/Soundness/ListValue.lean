import MojoGrimoireProofs.Soundness.CallStore

/-!
The values that the locals of the fragment hold: an `Int`, a `Bool`, or a
list of either, every element complete. Such a value leaves `uninit`
when it is taken out of its cell, and has the same type after narrowing.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- The type of a local of the fragment: `Int`, `Bool`, or a list of
either. -/
def LocalTy (t : Ty) : Prop := (t = .int ∨ t = .bool) ∨ ∃ u, t = .list u ∧ (u = .int ∨ u = .bool)

/-- A complete value of a local's type: a scalar of a scalar type, or a
list of scalars of its element type, which counts no element as missing. -/
inductive LocalValue : Ty → Value → Prop where
  | scalar {t v} (typed : ScalarValue t v) : LocalValue t v
  | list {u} {es : Storage Value} {cap : Nat} (elem : u = .int ∨ u = .bool) (counted : es.Counted)
      (typed : ∀ w ∈ es.toList, ScalarValue u w) : LocalValue (.list u) (.list es cap)

/-- A local of a scalar type holds a scalar. -/
theorem LocalValue.toScalar {t v} (h : LocalValue t v) (scalar : t = .int ∨ t = .bool) :
    ScalarValue t v := by
  cases h with
  | scalar typed => exact typed
  | list => rcases scalar with h | h <;> cases h

/-- A local's value stays one of its type when its integer literals
narrow. -/
theorem LocalValue.narrow {t v} (h : LocalValue t v) : LocalValue t v.narrow := by
  cases h with
  | scalar typed => exact .scalar typed.narrow
  | list elem counted typed => exact .list elem counted typed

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

/-- A list whose elements are all scalars has none missing. -/
theorem holes_scalars {u : Ty} {es : Storage Value} (counted : es.Counted) (typed : ∀ w ∈ es.toList, ScalarValue u w) :
    es.holes = 0 := by
  rw [counted, List.countP_eq_zero]
  intro w mem
  cases typed w mem <;> simp [Stored.hole, Value.initialized]

/-- Every part of a local's value can be read. -/
theorem LocalValue.initialized {t v} (h : LocalValue t v) : v.initialized = true := by
  cases h with
  | scalar typed => cases typed <;> rfl
  | list elem counted typed => simp [Value.initialized, holes_scalars counted typed]

/-- What a local's value leaves when it is taken out of its cell. -/
theorem LocalValue.blank {t v} (h : LocalValue t v) : v.blank = .uninit := by
  cases h with
  | scalar typed => cases typed <;> rfl
  | list => rfl

/-- An element that a position finds is one of the list's. -/
theorem mem_of_getElem? {es : Storage Value} {j : Nat} {v : Value} (found : es[j]? = some v) : v ∈ es.toList :=
  List.mem_of_getElem? ((Storage.getElem?_toList es j).trans found)

end MojoGrimoire.Soundness
