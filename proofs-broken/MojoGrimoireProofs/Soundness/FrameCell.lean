import MojoGrimoireProofs.Soundness.ScalarOperand
import MojoGrimoireProofs.Soundness.ListValue
import MojoGrimoireProofs.Soundness.StructValue
import MojoGrimoireProofs.Soundness.RefScope

/-!
The cells of the variables of a frame, one at a time. A variable that is
no reference is bound at a part of a cell, owned when the function owns
it: the root of the cell for a scalar or a list variable, which holds a
blank or a complete value of its type, and any part of a cell that holds
a struct for a read-only or mutable borrow of a whole value. A reference bound with `ref` has a binding the function does not
own, which writes through. Two variables of different names that are no
references are apart when their cells overlap only if both are `read`.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp MojoGrimoire.Check.TypeCleanup

/-- The cell of a variable of the fragment, a scalar or a list of
scalars, is blank or complete. Definite initialization and definite
emptiness each restrict the choice made by the current path. The cell of a
parameter that the function does not own always holds a complete value. -/
structure ScalarCell (v : VarState) (w : Value) : Prop where
  access : ScalarAccess v.access
  ty : LocalTy v.ty
  fits : w = .uninit ∨ LocalValue v.ty w
  full : initialized v.uninit [] = true → LocalValue v.ty w
  empty : initialized v.held [] = true → w = .uninit
  borrowed : v.access ≠ .owned → LocalValue v.ty w

/-- A complete scalar or list occupies a cell of its type when the
variable is not definitely empty. -/
theorem ScalarCell.filled {v : VarState} {w} (access : ScalarAccess v.access)
    (typed : LocalValue v.ty w) (held : initialized v.held [] = false) : ScalarCell v w :=
  ⟨access, typed.ty, .inr typed, fun _ => typed, by simp [held], fun _ => typed⟩

/-- A cell that holds a scalar fits a variable whose cell it held one of
the same type. -/
theorem ScalarCell.overwrite {v : VarState} {t : Ty} {w w' : Value} (cell : ScalarCell v w)
    (old : ScalarValue t w) (new : ScalarValue t w') : ScalarCell v w' := by
  have ty : v.ty = t := by
    rcases cell.fits with rfl | typed
    · cases old
    · exact typed.scalarTy old
  have typed : ScalarValue v.ty w' := by rw [ty]; exact new
  refine .filled cell.access (.scalar typed) (Bool.eq_false_iff.mpr fun held => ?_)
  have blank := cell.empty held
  subst blank
  cases old

/-- The cell of a scalar or a list variable holds no struct. -/
theorem ScalarCell.notStruct {v : VarState} {w : Value} (cell : ScalarCell v w) (s : Name)
    (fs : List (Name × Value)) : w ≠ .struct s fs := by
  intro eq
  rcases cell.fits with h | h
  · rw [eq] at h
    cases h
  · generalize v.ty = t at h
    rw [eq] at h
    cases h with
    | scalar typed => cases typed

end MojoGrimoire.Soundness
