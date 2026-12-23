import MojoGrimoireProofs.Check.ListPassing
import MojoGrimoireProofs.Soundness.ListStore
import MojoGrimoireProofs.Soundness.ScalarRead
import MojoGrimoireProofs.Soundness.ScalarLocals
import MojoGrimoireProofs.Soundness.ScalarWeaker
import MojoGrimoireProofs.Soundness.ListIndexCheck
import MojoGrimoireProofs.Soundness.ScalarMutCheck
import MojoGrimoireProofs.Soundness.ScalarArgCheck
import MojoGrimoireProofs.Check.ElementRead
import MojoGrimoireProofs.Soundness.ScalarEval

/-!
The mutable element case for the mixed argument induction of #36 step 4.
The single argument check supplies its typing and permission to change
the list. Exclusivity comes from the enclosing call. Preparation includes
the temporary step of `argsOrder`: even an integer element of a list
stays at its path, unlike an element of an integer (#36 step 8).
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- A direct list variable whose element can be lent to a mutable
parameter. Initialization is required only in reachable flow. -/
inductive CheckedListElement (prog : Program) (s : Check.State) (x : Name) (i : Expr) (u : Ty) : Prop where
  | element {v : VarState} (found : s.vars.find? (·.name == x) = some v)
      (access : ScalarAccess v.access) (ty : v.ty = .list u) (scalar : u = .int ∨ u = .bool)
      (change : v.access.canChange = true) (init : Strict s → initialized v.uninit [] = true)
      (index : ScalarTypedAs prog (Strict s) s.vars i .int)

end MojoGrimoire.Soundness
