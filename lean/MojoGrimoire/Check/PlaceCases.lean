import MojoGrimoire.Check.Expr
import MojoGrimoire.Check.Methods

/-!
What the checks of a place do, one case at a time (ADR-2026-12-04-1042):
`typePlace` and `indicesOf`, and the missing getter of a subscript of a
struct with a setter and no getter with the check that rejects it (#298).
The proofs this change adds or rewrites reach these functions only through
these lemmas, never by unfolding them; under the ADR, an older proof that
was not touched may still unfold one.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The missing getter of a read subscript of no type. -/
theorem missingGetter_none (prog : Program) : missingGetter prog none = none := rfl

/-- The missing getter of a read subscript of type `t`: `missingMethod` of
`__getitem__` when `t` declares a setter and no getter, and none
otherwise. -/
theorem missingGetter_some (prog : Program) (t : Ty) :
    missingGetter prog (some t) =
      (if hasMethod prog t "__setitem__" then lacks prog "__getitem__" (some t) else none) :=
  rfl

/-- The check rejects the error of a read subscript when there is one. -/
theorem rejectMissingGetter_some (prog : Program) {t : Option Ty} {err : CheckError}
    (h : missingGetter prog t = some err) : rejectMissingGetter prog t = throw err := by
  unfold rejectMissingGetter
  rw [h]

/-- The check does nothing when a read subscript has no missing getter. -/
theorem rejectMissingGetter_none (prog : Program) {t : Option Ty}
    (h : missingGetter prog t = none) : rejectMissingGetter prog t = pure () := by
  unfold rejectMissingGetter
  rw [h]

/-- Checking the indices of a place types it when the check fails. -/
theorem checkIndices_def (prog : Program) (p : Place) :
    checkIndices prog p =
      typedFirst (do unless ← throughGetter prog p do typePlace prog p) (indicesOf prog p) := by
  simp only [checkIndices]

/-- Typing a place that is a variable gives its declared type. -/
theorem placeTy_var (prog : Program) (x : Name) :
    placeTy prog (.var x) = (do pure (← lookup x).ty) := by
  simp only [placeTy]

/-- Typing a place that is a field gives the field's type. -/
theorem placeTy_field (prog : Program) (p : Place) (f : Name) :
    placeTy prog (.field p f) = (do placeTy.liftM (fieldOf prog (← placeTy prog p) f)) := by
  simp only [placeTy]

/-- Typing a place that is a subscript gives the type of the elements of
the place it indexes. -/
theorem placeTy_index (prog : Program) (p : Place) (i : Expr) :
    placeTy prog (.index p i) = (do placeTy.liftM (indexedOf (← placeTy prog p))) := by
  simp only [placeTy]

/-- A transferred place has the type of the place. -/
theorem placeTy_transferred (prog : Program) (p : Place) :
    placeTy prog (.transferred p) = placeTy prog p := by
  simp only [placeTy]

/-- The subscript `p[i]`, once its index is evaluated, requires that no
later change invalidates `p`, and records a change of an array that may
change. -/
theorem subscript_def (prog : Program) (p : Place) (k : Nat) :
    subscript prog p k = (do
      requireUnchanged prog p k
      unless ← subscriptsMutable p do return
      if (← placeTy prog p) matches .array .. then recordChange prog p true) := by
  simp only [subscript]
  rfl

/-- A list has no setter, so reading a subscript of a list has no missing
getter. -/
theorem rejectMissingGetter_list (prog : Program) (u : Ty) :
    rejectMissingGetter prog (some (.list u)) = pure () := by
  apply rejectMissingGetter_none
  rw [missingGetter_some]
  have h : hasMethod prog (.list u) "__setitem__" = false := by
    simp only [hasMethod]
    decide
  rw [h]
  rfl

/-- Typing a place that is a variable looks the variable up. -/
theorem typePlace_var (prog : Program) (x : Name) :
    typePlace prog (.var x) = (do let _ ← lookup x) := by
  simp only [typePlace]

/-- Typing a place that is a field types the place it is in and then its
own type. -/
theorem typePlace_field (prog : Program) (p : Place) (f : Name) :
    typePlace prog (.field p f) = (do typePlace prog p; let _ ← placeTy prog (.field p f)) := by
  simp only [typePlace]

/-- Typing a place that is a subscript types the place it indexes, rejects
a receiver whose type has a setter and no getter, then checks its index and
gives the type of the element read. -/
theorem typePlace_index (prog : Program) (p : Place) (i : Expr) :
    typePlace prog (.index p i) = (do
      typePlace prog p
      let t ← placeTy prog p
      rejectMissingGetter prog (some t)
      let _ ← lift (indexedOf t)
      checkIndex prog (some t) i
      let _ ← placeTy prog (.index p i)) := by
  simp only [typePlace]

/-- Typing a transferred place types the place, and rejects a transfer of
a place with no origin of its own, or one that may not change, unless
values of its type are used by value. -/
theorem typePlace_transferred (prog : Program) (p : Place) :
    typePlace prog (.transferred p) = (do
      typePlace prog p
      unless byValueIn prog (← placeTy prog p) do
        if ← noOwnOrigin p then throw (CheckError.transferFromElement p)
        unless (← lookup (splitPlace p).1).access.canChange do
          throw (CheckError.transferFromBorrowed p)) := by
  simp only [typePlace]

/-- A variable has no index to check. -/
theorem indicesOf_var (prog : Program) (x : Name) : indicesOf prog (.var x) = pure () := by
  simp only [indicesOf]

/-- The indices of a field are those of the place it is in. -/
theorem indicesOf_field (prog : Program) (p : Place) (f : Name) :
    indicesOf prog (.field p f) = indicesOf prog p := by
  simp only [indicesOf]

/-- The indices of a subscript are those of the place it indexes, then its
own index, checked as an `Int`. A receiver whose type has a setter and no
getter is rejected first. A change of an array that may change is
recorded, and a constant index that is negative or past the last element is
rejected once the index is evaluated. -/
theorem indicesOf_index (prog : Program) (p : Place) (i : Expr) :
    indicesOf prog (.index p i) = (do
      indicesOf prog p
      let base ← operandTy prog (.place p)
      rejectMissingGetter prog base
      let k ← mark
      checkIndex prog base i
      subscript prog p k
      if let some k := constInt i then
        let n := fixedLength (← placeTy prog p)
        if k < 0 then
          let err := CheckError.negativeIndex (.index p i)
          if n.isSome then instThrow err else instRecord (.fail err)
        if let some n := n then
          if n ≤ k then instThrow (CheckError.constantIndexOutOfBounds (.index p i))) := by
  simp only [indicesOf]
  rfl

/-- The indices of a transferred place: it needs an origin of its own, its
indices are checked, and its value must be transferable. -/
theorem indicesOf_transferred (prog : Program) (p : Place) :
    indicesOf prog (.transferred p) = (do
      requireOwnOrigin prog p
      indicesOf prog p
      let _ ← requireTransferable prog p) := by
  simp only [indicesOf]

end MojoGrimoire.Check
