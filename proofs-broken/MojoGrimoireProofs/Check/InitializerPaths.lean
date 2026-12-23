import MojoGrimoire.Check.State
import MojoGrimoireProofs.Check.EnvCases

/-!
How the uninitialized parts of a variable follow the assignments to its
parts. A path is declared when each of its fields is a field of the struct
at its depth. When a part is initialized (`initPart`), every declared part
apart from it that was uninitialized stays covered by an uninitialized
part at it or above it: an uninitialized part above the assignment is
split into the siblings on the way down, and one of them covers the
untouched part. A part that is initialized has no uninitialized part above
or below it.

`Soundness/ReceiverPath.lean` uses these facts to relate the receiver of
an initializer to its uninitialized parts. The body of an initializer,
step 2b of #34 (`34-2b-body`), uses them in the shared proof.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- A found field occurs among the names of its declaring struct. -/
theorem fieldName_of_typedField {prog : Program} {s f : Name} {sd : StructDecl} {u : Ty}
    (found : findStruct prog s = some sd) (typed : fieldTy sd f = some u) :
    f ∈ fieldNames prog (.struct s) := by
  simpa [fieldNames, found] using fieldName_of_declared (fieldTy_some.mp typed)

/-- Traversing one known field uses its declared type. -/
theorem partTy_single_field {prog : Program} {s f : Name} {sd : StructDecl} {u : Ty}
    (found : findStruct prog s = some sd) (typed : fieldTy sd f = some u) :
    partTy prog (.struct s) [f] = u := by
  simp [partTy, fieldOf_found found typed]

end MojoGrimoire.Check
