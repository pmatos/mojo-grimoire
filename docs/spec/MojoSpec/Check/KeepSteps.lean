import VersoManual
import MojoGrimoire.Check.KeepSteps
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Indices, operators and calls keep the variables" =>

:::moduleDocs
:::

Expecting a type, rejecting a missing getter, and the copies, indices,
binary operations and calls whose checks keep the variable records keep
them too. A call of plain arguments does, once they are checked.

:::readable MojoGrimoire.Check.Untouched.expect_readonly MojoGrimoire.Check.Untouched.rejectMissingGetter_readonly MojoGrimoire.Check.Untouched.Preserves.copyLastIfList MojoGrimoire.Check.Untouched.resultCopyLast_vars MojoGrimoire.Check.Untouched.passExprArg_vars
Expecting a type and rejecting a missing getter read the state. Copying
the last value of a list keeps an observation that the copied step keeps,
and so does copying a result last. A value passed to a parameter keeps
the variable records when its checks do.
:::

:::readable MojoGrimoire.Check.Untouched.checkIndex_vars MojoGrimoire.Check.Untouched.checkBinary_vars MojoGrimoire.Check.Untouched.checkBinaryTemps_vars
An index keeps the variable records when its checks do. A binary
operation keeps them when the checks of its operands, of its left
operand's ownership and of its right operand's cells do. The temporaries
of a binary operation keep them when the check of the operation does, for
every check of its right operand that keeps them, and its operands load
no getter that needs a cleanup.
:::

:::readable MojoGrimoire.Check.Untouched.finishCall_vars MojoGrimoire.Check.Untouched.forM_checkPrintLiteralDrops_plain MojoGrimoire.Check.Untouched.checkPrintMoves_plain
Once its plain arguments are checked, a call keeps the variable records,
and printing plain arguments has no literal elements to move or drop.
:::

```pins
MojoGrimoire.Check.Untouched.checkPrintMoves_plain 11523869177284599707

MojoGrimoire.Check.Untouched.expect_readonly 18057333367377809033

MojoGrimoire.Check.Untouched.rejectMissingGetter_readonly 5118352855321152867

MojoGrimoire.Check.Untouched.Preserves.copyLastIfList 6211236481194006083

MojoGrimoire.Check.Untouched.resultCopyLast_vars 11058481012067963197

MojoGrimoire.Check.Untouched.passExprArg_vars 1807490920310078250

MojoGrimoire.Check.Untouched.checkIndex_vars 18290930349161038479

MojoGrimoire.Check.Untouched.checkBinary_vars 16636419522811088279

MojoGrimoire.Check.Untouched.checkBinaryTemps_vars 2354776899185564946

MojoGrimoire.Check.Untouched.finishCall_vars 12949405770386131247

MojoGrimoire.Check.Untouched.forM_checkPrintLiteralDrops_plain 6227262424466793840
```
