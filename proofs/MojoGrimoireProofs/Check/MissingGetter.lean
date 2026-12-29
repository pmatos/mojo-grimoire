import MojoGrimoire.Check.Methods

/-!
The missing getter of a read subscript or attribute: that of a struct
with a setter and no getter, and the check that rejects it (#298).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

theorem missingGetter_none (prog : Program) (i : Expr) (r : Resolutions) : missingGetter prog i r none = none := rfl

/-- The missing getter of a read subscript of type `t`, which is not that of a
type with all of its parameters: the error of the setter's resolution, or else `missingMethod` of its getter, when `t`
declares a setter and no getter, and none otherwise. -/
theorem missingGetter_some (prog : Program) (i : Expr) (r : Resolutions) (t : Ty) :
    missingGetter prog i r (some t) =
      (let (getter, setter) := if (attribute? i).isSome then ("__getattr__", "__setattr__") else ("__getitem__", "__setitem__")
      if let some x := wholeTypeValue? t then some (.arityMismatch x 0 1) else
      if hasMethod prog t setter then
        (lacks prog getter (some t)).map fun err => (structMisfit prog r t setter).getD err
      else none) :=
  rfl

/-- The check of a read subscript looks for its missing getter from the
structs that the state says the declarations resolve in their order. -/
theorem rejectMissingGetter_run (prog : Program) (i : Expr) (t : Option Ty) (s : State) :
    (rejectMissingGetter prog i t).run s =
      (match missingGetter prog i s.resolved t with
        | some err => throw err
        | none => pure () : CheckM Unit).run s := rfl

/-- The check rejects the error of a read subscript when there is one. -/
theorem rejectMissingGetter_some (prog : Program) (i : Expr) {t : Option Ty} {err : CheckError} {s : State}
    (h : missingGetter prog i s.resolved t = some err) :
    (rejectMissingGetter prog i t).run s = .error err := by
  rw [rejectMissingGetter_run, h]
  rfl

/-- The check does nothing when a read subscript has no missing getter. -/
theorem rejectMissingGetter_none (prog : Program) (i : Expr) {t : Option Ty} {s : State}
    (h : missingGetter prog i s.resolved t = none) :
    (rejectMissingGetter prog i t).run s = .ok ((), s) := by
  rw [rejectMissingGetter_run, h]
  rfl

/-- The check does nothing for a type that has no missing getter, whatever
the structs resolved. -/
theorem rejectMissingGetter_never (prog : Program) (i : Expr) {t : Option Ty}
    (h : ∀ r, missingGetter prog i r t = none) : rejectMissingGetter prog i t = pure () := by
  apply StateT.ext
  intro s
  rw [rejectMissingGetter_none prog i (h s.resolved)]
  rfl

/-- A list has no setter, so reading a subscript of a list has no missing
getter. -/
theorem missingGetter_list (prog : Program) (i : Expr) (r : Resolutions) (u : Ty) :
    missingGetter prog i r (some (.list u)) = none := by
  have item : hasMethod prog (.list u) "__setitem__" = false := by
    simp only [hasMethod]
    decide
  have named : hasMethod prog (.list u) "__setattr__" = false := by
    simp only [hasMethod]
    decide
  rw [missingGetter_some]
  cases (attribute? i).isSome
  · change (if hasMethod prog (.list u) "__setitem__" = true then _ else none) = none
    rw [item]
    rfl
  · change (if hasMethod prog (.list u) "__setattr__" = true then _ else none) = none
    rw [named]
    rfl

/-- So the check does nothing for a list. -/
theorem rejectMissingGetter_list (prog : Program) (i : Expr) (u : Ty) :
    rejectMissingGetter prog i (some (.list u)) = pure () :=
  rejectMissingGetter_never prog i fun r => missingGetter_list prog i r u

end MojoGrimoire.Check
