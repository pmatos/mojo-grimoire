import MojoGrimoire.Core.Syntax

/-!
Which places and expressions run a call when they are evaluated. One that runs
none can be evaluated again with no effect of its own.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

mutual
/-- Whether evaluating the inferred place `p` runs a call. -/
def placeRunsCall : Place → Bool
  | .var _ => false
  | .field p _ | .transferred p => placeRunsCall p
  | .index p i => placeRunsCall p || exprRunsCall i
  | .deref .. => true

/-- Whether evaluating the inferred expression `e` runs a call, as a
subscript of a struct and an operator of one do too. -/
def exprRunsCall : Expr → Bool
  | .int _ | .num _ | .bool _ | .str _ | .funRef _ => false
  | .place p | .transfer p | .copy p => placeRunsCall p
  | .unary _ a | .temp _ a | .withDrops a .. => exprRunsCall a
  | .binary _ a b => exprRunsCall a || exprRunsCall b
  | .list _ es | .listInit _ es => anyRunsCall es
  | .call .. | .callValue .. | .method .. => true

/-- Whether evaluating one of the inferred expressions `es` runs a call. -/
def anyRunsCall : List Expr → Bool
  | [] => false
  | e :: es => exprRunsCall e || anyRunsCall es
end

end MojoGrimoire.Parse
