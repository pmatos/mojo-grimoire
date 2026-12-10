import VersoManual
import MojoGrimoire.Check.KeepSteps
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Indices, operators and calls keep the variables" =>

:::moduleDocs (fingerprint := "12453586531221855862")
:::

Expecting a type, rejecting a missing getter, and the copies, indices,
binary operations and calls whose checks keep the variable records keep
them too. A call of plain arguments does, once they are checked.

:::readable MojoGrimoire.Check.Untouched.expect_readonly MojoGrimoire.Check.Untouched.rejectMissingGetter_readonly MojoGrimoire.Check.Untouched.Preserves.copyLastIfList MojoGrimoire.Check.Untouched.resultCopyLast_vars MojoGrimoire.Check.Untouched.passExprArg_vars (fingerprint := "4023487462837578530")
Expecting a type and rejecting a missing getter read the state. Copying
the last value of a list keeps an observation that the copied step keeps,
and so does copying a result last. A value passed to a parameter keeps
the variable records when its checks do.
:::

:::readable MojoGrimoire.Check.Untouched.checkIndex_vars MojoGrimoire.Check.Untouched.checkBinary_vars MojoGrimoire.Check.Untouched.checkBinaryTemps_vars (fingerprint := "15435487855461913972")
An index keeps the variable records when its checks do. A binary
operation keeps them when the checks of its operands, of its left
operand's ownership and of its right operand's cells do. The temporaries
of a binary operation keep them when the check of the operation does, for
every check of its right operand that keeps them, and its operands load
no getter that needs a cleanup.
:::

:::readable MojoGrimoire.Check.Untouched.finishCall_vars MojoGrimoire.Check.Untouched.forM_checkPrintLiteralDrops_plain (fingerprint := "12686669913304830584")
Once its plain arguments are checked, a call keeps the variable records,
and `print` of plain arguments checks no drop around a literal.
:::
