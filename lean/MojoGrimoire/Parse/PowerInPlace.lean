import MojoGrimoire.Check.Exponent
import MojoGrimoire.Parse.InferExpr

/-!
The exponent of `p **= e` on a number or a vector (#1596), inferred on its
own, as the `Int` that the in-place method takes
(`MojoGrimoire.Check.exponentCall`), whatever the base.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The inferred exponent `e` of an in-place power, of the type beside it, as
the `Int` that `__ipow__` takes. A value of another type is given to
`exponentCall`, which does not take it, and a float literal is the exponent of
an `Int`, whose power has the same unmet constraint. -/
def heldExponent : Expr × Option Ty → Expr
  | (e@(.num (.literal _)), _) => .binary .pow (.int 1) e
  | (e, some t) => if t == .int then e else .call exponentCall [e]
  | (e, none) => e

/-- The exponent `e` of an in-place power, inferred as the `Int` that it is
(`heldExponent`). A number of lanes converts to it. -/
def powerInPlace (prog : Program) (env : TyEnv) (e : Expr) : Expr × Option Ty :=
  let expected := if startsExpected e || e matches .list .. then .int else .unknown
  let r := inferExpr prog env expected e
  (heldExponent ((lengthAs? prog .int r).getD r), some .int)

/-- The other operand `e` of `p op= e`: as it is written, but for the exponent of
a power of a number that is no `Int`, which is what rejects it
(`powerInPlace`). -/
def exponentOf (prog : Program) (env : TyEnv) (op : BinOp) (p : Place) (e : Expr) : Expr :=
  if op != .pow || !(env.placeTy prog p).any (·.isNum) then e else
  match (powerInPlace prog env e).1 with
  | r@(.call f _) => if f == exponentCall then r else e
  | r@(.binary .pow (.int 1) (.num (.literal _))) => r
  | _ => e

end MojoGrimoire.Parse
