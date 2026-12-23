import MojoGrimoireProofs.Soundness.ListIndex
import MojoGrimoireProofs.Soundness.ScalarLocals

/-! Replacing a scalar list cell, appending, popping and storing
at a fixed index update one list root and preserve the other cells. Only writable variables may change a list. An `Int` literal is stored as an `Int`. -/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- Reading a complete scalar changes nothing. -/
theorem readScalarValue {m : Machine} {u : Ty} {v : Value} (scalar : ScalarValue u v) :
    ReadOnly (readValue v) m v := by
  cases scalar <;> exact ReadOnly.pure _ _

/-- A scalar `Int`, from a variable or a literal, is read as an integer. -/
theorem ScalarValue.asInt {v : Value} (h : ScalarValue .int v) : ∃ k, asInt v = pure k := by
  cases h <;> exact ⟨_, rfl⟩

/-- Replacing the first occurrence of an already found variable with
itself leaves the frame's variable list as it was. -/
theorem setVar_found_self {vars : List VarState} {v : VarState}
    (found : vars.find? (·.name == v.name) = some v) : setVar.go v vars = vars := by
  induction vars with
  | nil => simp at found
  | cons w rest ih =>
    rw [List.find?_cons] at found
    split at found
    · cases found
      simp [setVar.go]
    · rename_i different
      simp [setVar.go, different, ih found]

end MojoGrimoire.Soundness
