import MojoGrimoireProofs.Soundness.InitializerClear
import MojoGrimoireProofs.Check.InitializerAssign
import MojoGrimoireProofs.Check.InitializerEntry
import MojoGrimoireProofs.Soundness.InitializerEffectCheck
import MojoGrimoireProofs.Soundness.ListIndexCheck
import MojoGrimoireProofs.Soundness.ScalarEval
import MojoGrimoireProofs.Check.InitializerReturn
import MojoGrimoireProofs.Soundness.InitializerReplace
import MojoGrimoireProofs.Soundness.InitializerFlow

/-!
A recursive construction uses a fresh receiver. When evaluating its
arguments the old receiver is still readable if the return mentions it,
and otherwise may already be blank. In either case the recursive call
can change only ordinary scalar parameters of the enclosing initializer.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

variable {prog : Program}

mutual
/-- Clearing a nested struct retains the slots for its fields. A struct
with no fields becomes a single uninitialized leaf. -/
theorem InitializerValue.blank : {t : Ty} → {v : Value} → InitializerValue prog t v →
    InitializerValue prog t v.blank
  | _, _, .uninit leaf => .uninit leaf
  | _, _, .emptyStruct found empty => .emptyStruct found empty
  | _, _, .scalar typed => by cases typed <;> exact .uninit (by simp)
  | _, _, .struct (fs := []) found fields => by
    exact .emptyStruct found (by simpa using fields.names.symm)
  | _, _, .struct (fs := _ :: _) found fields => .struct found (InitializerFields.blank fields)

/-- A cleared field list has the same declared names and types. -/
theorem InitializerFields.blank : {ds : List (Name × Ty)} → {fs : List (Name × Value)} →
    InitializerFields prog ds fs → InitializerFields prog ds (Value.blankFields fs)
  | _, _, .nil => .nil
  | _, _, .cons head tail => .cons (InitializerValue.blank head) (InitializerFields.blank tail)
end

end MojoGrimoire.Soundness
