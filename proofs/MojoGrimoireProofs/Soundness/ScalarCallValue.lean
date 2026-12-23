import MojoGrimoireProofs.Soundness.Execution
import MojoGrimoire.Soundness.Statement
import MojoGrimoireProofs.Soundness.ScalarOrder
import MojoGrimoireProofs.Soundness.ScalarBind
import MojoGrimoireProofs.Soundness.StructCall
import MojoGrimoireProofs.Soundness.StructArgs

/-!
A call evaluates its arguments in order and reads them from the store
the last one leaves. It binds scalar values to fresh cells, borrows
distinct caller cells for mutable scalars, and borrows struct values
from temporaries or places in the caller's store. Read-only struct
borrows may overlap. Given safety at smaller fuel, only the mutable
scalars can change among the caller's cells after argument evaluation.
The call returns a value of the declared type or destroys the result
when the call is a statement.
-/

namespace MojoGrimoire.Soundness

variable {building : Bool}
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- The variables of `env` that the arguments `args` pass to the `mut`
parameters among `params`. -/
def mutBindings (env : Env) (args : List Expr) (params : List Param) : Env :=
  env.filter fun b => (mutNames args params).contains b.1

/-- The variables a call passes `mut` are variables of the caller. -/
theorem mutBindings_sub (env : Env) (args : List Expr) (params : List Param) :
    ∀ b ∈ mutBindings env args params, b ∈ env :=
  fun _ mem => (List.mem_filter.mp mem).1

end MojoGrimoire.Soundness
