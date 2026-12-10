import VersoManual
import MojoGrimoire.Check.ElaborationSwapStep
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The induction over the checks of expressions" =>

:::moduleDocs (fingerprint := "11785435510907550910")
:::

:::readable MojoGrimoire.Check.SwapPreservation.SwapBelow (fingerprint := "15677751671417352600")
The checks of an expression, a place, its indices, a call's arguments and a literal's elements call each other on smaller values, or on the same value at a lower level. Each check has a level, and a call on a value has the measure five times the value's size plus the check's level. The measure of every call a check makes is below the measure of the check. The induction holds below a measure when each check gives the same action under the declarations of the explicit form on every value whose measure is below it.
:::

:::readable MojoGrimoire.Check.SwapPreservation.typePlace_step MojoGrimoire.Check.SwapPreservation.requireOwnOrigin_step MojoGrimoire.Check.SwapPreservation.indicesOf_step MojoGrimoire.Check.SwapPreservation.checkIndices_step MojoGrimoire.Check.SwapPreservation.checkIndex_step (fingerprint := "18215042094640371840")
Typing a place, the check that a transferred place has an origin of its own, the checks of a place's indices and of one index, are the same under the declarations of the explicit form when the induction holds below their measure.
:::

:::readable MojoGrimoire.Check.SwapPreservation.typeArgs_step MojoGrimoire.Check.SwapPreservation.ownArgs_step MojoGrimoire.Check.SwapPreservation.checkOperands_step MojoGrimoire.Check.SwapPreservation.literalElems_step MojoGrimoire.Check.SwapPreservation.checkArgs_step MojoGrimoire.Check.SwapPreservation.lenLiteral_step MojoGrimoire.Check.SwapPreservation.lenFirst_step MojoGrimoire.Check.SwapPreservation.typeArg_step MojoGrimoire.Check.SwapPreservation.checkArg_step MojoGrimoire.Check.SwapPreservation.printArg_step MojoGrimoire.Check.SwapPreservation.printArgs_step (fingerprint := "3943557274024461762")
Typing the arguments of a call, its own arguments, the operands of a list built from its arguments, the elements of a literal, the arguments and each argument of a call, a literal passed to `len`, and an argument of `print` and the arguments of `print`, are the same under the declarations of the explicit form when the induction holds below their measure.
:::
