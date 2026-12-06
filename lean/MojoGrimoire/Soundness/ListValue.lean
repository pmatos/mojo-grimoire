import MojoGrimoire.Soundness.CallFrame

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
    refine ReadOnly.bind (a := ()) ?_ (destroyScalars prog fuel m es fun x mem => typed x (.tail _ mem))
    cases fuel with
    | zero => exact ReadOnly.out _ _
    | succ n => cases typed w (.head _) <;> exact (ReadOnly.pure _ _).nested 3

/-- Destroying a local's value changes nothing, and may exhaust the fuel
or the depth. -/
theorem destroyLocal {t v} (h : LocalValue t v) (prog : Program) (fuel : Nat) (m : Machine) :
    ReadOnly (destroy prog fuel v) m () := by
  cases fuel with
  | zero => exact ReadOnly.out _ _
  | succ n =>
    cases h with
    | scalar typed => cases typed <;> exact (ReadOnly.pure _ _).nested 3
    | list _ typed => exact (destroyScalars prog n m _ typed).nested 3

end MojoGrimoire.Soundness
