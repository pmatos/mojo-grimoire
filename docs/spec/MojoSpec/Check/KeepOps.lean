import VersoManual
import MojoGrimoire.Check.KeepOps
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Operators keep the variables" =>

:::moduleDocs
:::

The checks of the operands of an operator keep the variable records: the
test of a Boolean operand, the convention of a left operand, the type of
the result, and the temporaries of a logical operation whose right
operand destroys nothing.

:::readable MojoGrimoire.Check.Untouched.resultIsBool_readonly MojoGrimoire.Check.Untouched.testOperand_vars MojoGrimoire.Check.Untouched.leftTest_vars MojoGrimoire.Check.Untouched.leftConvention_readonly MojoGrimoire.Check.Untouched.checkedBinaryTy_vars
Deciding whether a result is a `Bool`, testing an operand and a left
operand, finding the convention of a left operand, and typing the result
of a binary operation keep the variable records.
:::

:::readable MojoGrimoire.Check.Untouched.zipWith_same MojoGrimoire.Check.Untouched.joinStates_vars MojoGrimoire.Check.Untouched.checkLogicTemps_vars
Merging a list with itself by a merge that keeps its first argument gives
the list, and joining two states with the same variable records keeps
them. The temporaries of `and` and `or` preserve both reachability and the variable records when
the check of the right operand does and the right operand destroys
nothing.
:::

```pins
MojoGrimoire.Check.Untouched.resultIsBool_readonly 661166912726917996

MojoGrimoire.Check.Untouched.testOperand_vars 4533400553994971732

MojoGrimoire.Check.Untouched.leftTest_vars 10795159780643923566

MojoGrimoire.Check.Untouched.leftConvention_readonly 8349993604192237534

MojoGrimoire.Check.Untouched.checkedBinaryTy_vars 4229236807194617008

MojoGrimoire.Check.Untouched.zipWith_same 14343956624431477877

MojoGrimoire.Check.Untouched.joinStates_vars 13545725209152852841

MojoGrimoire.Check.Untouched.checkLogicTemps_vars 6726507509780077324
```
