import VersoManual
import MojoGrimoire.Check.ElaborationSwapExpr
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Expressions under the declarations of the explicit form" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.SwapPreservation.expr_step MojoGrimoire.Check.SwapPreservation.listSource_step MojoGrimoire.Check.SwapPreservation.method_step MojoGrimoire.Check.SwapPreservation.swapBelow
Checking an expression is the same under the declarations of the explicit form when the induction holds below its measure, for every form of expression: each part is checked on a smaller value. So the induction holds below every measure.
:::

:::readable MojoGrimoire.Check.SwapPreservation.checkExprAs_eq MojoGrimoire.Check.SwapPreservation.checkExpr_eq MojoGrimoire.Check.SwapPreservation.typeArg_eq MojoGrimoire.Check.SwapPreservation.typeArgs_eq MojoGrimoire.Check.SwapPreservation.ownArgs_eq MojoGrimoire.Check.SwapPreservation.checkOperands_eq MojoGrimoire.Check.SwapPreservation.checkIndices_eq MojoGrimoire.Check.SwapPreservation.typePlace_eq MojoGrimoire.Check.SwapPreservation.requireOwnOrigin_eq MojoGrimoire.Check.SwapPreservation.checkArgs_eq MojoGrimoire.Check.SwapPreservation.checkArg_eq
Checking an expression, as a value or as a reference, is the same action under the declarations of the explicit form as under the source's, on every state, with the same result, final state and errors. So are typing an argument, a list of arguments or a place, the typing of arguments inside nested list literals, the checks of a list of operands, the rejection of a transfer of a value with no origin of its own, and the checks of a place's indices and of a call's arguments.
:::

```pins
MojoGrimoire.Check.SwapPreservation.expr_step 14139725807222515947

MojoGrimoire.Check.SwapPreservation.swapBelow 953778945468184156

MojoGrimoire.Check.SwapPreservation.checkExprAs_eq 487340657864750894

MojoGrimoire.Check.SwapPreservation.checkExpr_eq 5155727190443060253

MojoGrimoire.Check.SwapPreservation.typeArg_eq 6015133964099938563

MojoGrimoire.Check.SwapPreservation.typeArgs_eq 15716947846460526242

MojoGrimoire.Check.SwapPreservation.ownArgs_eq 3423312567421887702

MojoGrimoire.Check.SwapPreservation.checkOperands_eq 978214335205204265

MojoGrimoire.Check.SwapPreservation.checkIndices_eq 5746200986354308389

MojoGrimoire.Check.SwapPreservation.typePlace_eq 3230134913077232431

MojoGrimoire.Check.SwapPreservation.requireOwnOrigin_eq 3851742286531174590

MojoGrimoire.Check.SwapPreservation.checkArgs_eq 589738330579994729

MojoGrimoire.Check.SwapPreservation.checkArg_eq 18055899066885736821

MojoGrimoire.Check.SwapPreservation.listSource_step 13214972150644811438

MojoGrimoire.Check.SwapPreservation.method_step 16207689579751778344
```
