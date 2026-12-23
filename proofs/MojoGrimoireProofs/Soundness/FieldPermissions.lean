import MojoGrimoireProofs.Soundness.FieldReturn
import MojoGrimoireProofs.Soundness.ScopedBody
import MojoGrimoireProofs.Soundness.CheckFunctions
import MojoGrimoireProofs.Soundness.ScalarFrame
import MojoGrimoireProofs.Soundness.StructArgs
import MojoGrimoireProofs.Soundness.ScalarCallValue
import MojoGrimoire.Interp.Run
import MojoGrimoireProofs.Soundness.StructEval
import MojoGrimoireProofs.Soundness.ScalarStore
import MojoGrimoireProofs.Soundness.ScalarPrintValue
import MojoGrimoireProofs.Soundness.ScalarLocals
import MojoGrimoireProofs.Soundness.ScalarWeaker
import MojoGrimoireProofs.Soundness.StructCallCheck
import MojoGrimoireProofs.Check.KeepBlock
import MojoGrimoireProofs.Soundness.StructFragment
import MojoGrimoireProofs.Soundness.StructElab

/-!
A mutable parameter grants permission for its entire borrow, including
all the fields it can pass on. Nested calls return effects at the
argument paths. The block needs effects at its own parameter paths.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- Every variable with mutable parameter access is bound to a path
the current body may write. Locals need no such permission. -/
def FieldPermissions (vars : List VarState) (env : Env) (allowed : List Ref) : Prop :=
  ∀ v ∈ vars, v.access = .mutable → ∀ b, env.lookup v.name = some b → b.ref ∈ allowed

variable {prog : Program} {fd : FunDecl} {m : Machine} {env : Env}
  {vars : List VarState} {allowed : List Ref}

/-- Changing only initialization information keeps all permissions. -/
theorem FieldPermissions.weaken {after} (permit : FieldPermissions vars env allowed)
    (less : ScalarWeaker vars after) : FieldPermissions after env allowed := by
  intro v mem writable b lookup
  obtain ⟨old, member, h⟩ := less.mem mem
  exact permit old member (h.access.symm.trans writable) b (h.name ▸ lookup)

end MojoGrimoire.Soundness
