import MojoGrimoire.Check.Errors
import MojoGrimoire.Core.Program
import MojoGrimoire.Core.Quick.Memo

/-!
What a pass over a program knows of the resolution of its callees. The
program fixes what Mojo reports as it resolves a callee, so a pass finds it
once for each callee, however many calls there are (#979).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- What the callees of a program resolve to: the structs that its
declarations resolve in their order, `started` (#880), and from these the
error, if any, of the resolution of each callee that a call names, `callees`,
and of each method, `methods`, by the names of its struct and its own, with
its declaration. A callee that has no entry is resolved where it is used. -/
structure Resolutions where
  started : List Name := []
  callees : Memo Name (Option CheckError) := {}
  methods : Memo (Name × Name) (FunDecl × Option CheckError) := {}

/-- The structs resolved tell the resolutions of a program apart. -/
instance : BEq Resolutions := ⟨fun a b => a.started == b.started⟩

/-- The error of a resolution, if it fails. -/
def failure? : Except CheckError Unit → Option CheckError
  | .error err => some err
  | .ok _ => none

/-- The resolution that fails with the error `err?`, or with none. -/
def outcome (err? : Option CheckError) : Except CheckError Unit := err?.elim (.ok ()) .error

@[simp] theorem outcome_failure? (c : Except CheckError Unit) : outcome (failure? c) = c := by
  rcases c with err | ⟨⟨⟩⟩ <;> rfl

end MojoGrimoire.Check
