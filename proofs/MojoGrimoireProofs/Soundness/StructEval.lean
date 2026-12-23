import MojoGrimoireProofs.Soundness.InitializerCall
import MojoGrimoireProofs.Soundness.StructConstruct
import MojoGrimoireProofs.Soundness.StructGrammar

/-!
The runs of the two forms of expression that the struct fragment adds. A
field read of a `read` or `mut` struct parameter starts at its binding,
which names a whole struct at a root or a field. Evaluation gives a
scalar value, a result or a location for a later read. For a receiver under construction it suffices that
the path itself holds a whole value. A construction evaluates its arguments, each a
scalar expression or a construction of its field's type, and builds a
whole value of its struct.
-/

namespace MojoGrimoire.Soundness

variable {building : Bool}
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- What a construction's argument is, once evaluated, at the type of its
field: an operand of a scalar type, or the value of a struct type. -/
def FieldOperand (prog : Program) (t : Ty) (o : Operand) (store : Array Value) : Prop :=
  ((t = .int ∨ t = .bool) ∧ OperandAt store t o) ∨ ∃ S, t = .struct S ∧ ∃ v, o = .val v ∧ WholeValue prog t v

end MojoGrimoire.Soundness
