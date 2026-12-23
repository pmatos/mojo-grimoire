import MojoGrimoireProofs.Soundness.InitializerFrame

/-!
Scalar expressions for an initializer assignment and the arguments of
a fieldwise construction. A scalar parameter can be located and read
without consulting the partially initialized receiver.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- An integer, a Boolean or a scalar parameter of the initializer. -/
inductive InitializerAtom (ps : List Param) : Expr → Ty → Prop where
  | int (k : Int) : InitializerAtom ps (.int k) .int
  | bool (b : Bool) : InitializerAtom ps (.bool b) .bool
  | param {p : Param} (mem : p ∈ ps) (sc : scalarParam p = true) :
      InitializerAtom ps (.place (.var p.name)) p.ty

variable {ps : List Param} {e : Expr} {t : Ty} {prog : Program} {m : Machine} {rest : Env}

end MojoGrimoire.Soundness
