import VersoManual
import MojoGrimoire.Check.ElaborationSwapExpr
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Expressions under the declarations of the explicit form" =>

:::moduleDocs (fingerprint := "1489332926995064561")
:::

:::readable MojoGrimoire.Check.SwapPreservation.expr_step MojoGrimoire.Check.SwapPreservation.swapBelow (fingerprint := "4197096539357387008")
Checking an expression is the same under the declarations of the explicit form when the induction holds below its measure, for every form of expression: each part is checked on a smaller value. So the induction holds below every measure.
:::

:::readable MojoGrimoire.Check.SwapPreservation.checkExprAs_eq MojoGrimoire.Check.SwapPreservation.checkExpr_eq MojoGrimoire.Check.SwapPreservation.typeArg_eq MojoGrimoire.Check.SwapPreservation.typeArgs_eq MojoGrimoire.Check.SwapPreservation.ownArgs_eq MojoGrimoire.Check.SwapPreservation.checkOperands_eq MojoGrimoire.Check.SwapPreservation.checkIndices_eq MojoGrimoire.Check.SwapPreservation.typePlace_eq MojoGrimoire.Check.SwapPreservation.requireOwnOrigin_eq MojoGrimoire.Check.SwapPreservation.checkArgs_eq MojoGrimoire.Check.SwapPreservation.checkArg_eq (fingerprint := "365553693975399590")
Checking an expression, as a value or as a reference, is the same action under the declarations of the explicit form as under the source's, on every state, with the same result, final state and errors. So are typing an argument, a list of arguments or a place, the typing of arguments inside nested list literals, the checks of a list of operands, the rejection of a transfer of a value with no origin of its own, and the checks of a place's indices and of a call's arguments.
:::
