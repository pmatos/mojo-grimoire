import MojoGrimoireProofs.Check.ElaborationRootCleanup

/-!
Strict destruction before and after the evaluation of a non-binary
operation. An operation with a pre-call schedule
additionally validates its retained arguments at entry. The last-use transformation partitions the eligible
roots by parameter, reference origin and hidden temporary.
-/

namespace MojoGrimoire.Check.RootCleanup

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame

/-- Whether this outer expression enters a call or a method call, whose
cleanup depends on its receiver; a copy's does not. -/
def noCall : Expr → Bool
  | .call .. | .method .. => false
  | _ => true

/-- Whether the pre-operation group of `e` is destroyed plainly, with no
target through a reference: it is empty, or `e` is neither a call, a method
call nor a copy, whose pre group releases the target in place. -/
def prePlain (pre : List Place) (e : Expr) : Bool :=
  pre.isEmpty || (noCall e && !(e matches .copy ..))

end MojoGrimoire.Check.RootCleanup
