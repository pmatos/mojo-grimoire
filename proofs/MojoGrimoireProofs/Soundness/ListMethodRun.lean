import MojoGrimoireProofs.Soundness.ListMethodFrame
import MojoGrimoire.Interp.Run
import MojoGrimoireProofs.Soundness.ScalarCallValue
import MojoGrimoireProofs.Soundness.StructEval
import MojoGrimoireProofs.Soundness.ScalarStore
import MojoGrimoireProofs.Soundness.ScalarPrintValue
import MojoGrimoireProofs.Soundness.ScalarLocals
import MojoGrimoireProofs.Soundness.ScalarWeaker
import MojoGrimoireProofs.Soundness.StructCallCheck

/-! List mutation evaluates to its scalar result or `None` and
preserves the calling frame, even when the result is discarded. -/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- At the root of a statement or initializer, a list change operates on
one local while its operands use the scalar expression grammar. -/
inductive ListMutation (prog : Program) (strict : Prop) (vars : List VarState) : Expr → Ty → Prop where
  | append {x e u} : ListReceiver strict vars x u → ScalarTypedAs prog strict vars e u →
      ListMutation prog strict vars (.method (.var x) "append" [e]) .noneType
  | popLast {x u} : ListReceiver strict vars x u →
      ListMutation prog strict vars (.method (.var x) "pop" []) u
  | popIndex {x i u} : ListReceiver strict vars x u → ScalarTypedAs prog strict vars i .int →
      ListMutation prog strict vars (.method (.var x) "pop" [i]) u

end MojoGrimoire.Soundness
