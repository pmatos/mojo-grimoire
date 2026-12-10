import VersoManual
import MojoGrimoire.Check.KeepOps
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Operators keep the variables" =>

:::moduleDocs (fingerprint := "7268894936644302003")
:::

The checks of the operands of an operator keep the variable records: the
test of a Boolean operand, the convention of a left operand, the type of
the result, and the temporaries of a logical operation whose right
operand destroys nothing.

:::readable MojoGrimoire.Check.Untouched.resultIsBool_readonly MojoGrimoire.Check.Untouched.testOperand_vars MojoGrimoire.Check.Untouched.leftTest_vars MojoGrimoire.Check.Untouched.leftConvention_readonly MojoGrimoire.Check.Untouched.checkedBinaryTy_vars (fingerprint := "16616830487818766424")
Deciding whether a result is a `Bool`, testing an operand and a left
operand, finding the convention of a left operand, and typing the result
of a binary operation keep the variable records.
:::

:::readable MojoGrimoire.Check.Untouched.zipWith_same MojoGrimoire.Check.Untouched.joinStates_vars MojoGrimoire.Check.Untouched.checkLogicTemps_vars (fingerprint := "625260787006035448")
Merging a list with itself by a merge that keeps its first argument gives
the list, and joining two states with the same variable records keeps
them. So the temporaries of `and` and `or` keep the variable records when
the check of the right operand does and the right operand destroys
nothing.
:::
