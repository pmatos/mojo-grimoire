import VersoManual
import MojoGrimoire.Interp.FloatOperators
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Operators on floating-point values" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Interp.floatArithmetic MojoGrimoire.Interp.outsideByteFloat (pin := MojoGrimoire.Core.FloatOp.evalStored?) (pin := MojoGrimoire.Core.FloatOp.evalRuntimeByte?)
*Definition: arithmetic.* The result of `+`, `-`, `*`, `/`, `//` or `%` on two
numbers of one floating-point type is the exact result rounded to that type.
An operation on constants has that result. On 8-bit numbers that the running
program computes, an overflow of `+`, `-`, `*` or `/` can also give the
greatest finite number. Where the two results differ, evaluating the operation
is outside the subset, and so is any `//` or `%` of such numbers.
:::

:::readable MojoGrimoire.Interp.floatBinary (pin := MojoGrimoire.Core.ScalarFloat.powInt) (pin := MojoGrimoire.Core.ScalarFloat.powFloat?) (pin := MojoGrimoire.Core.SpecialFloat.mul?)
*Definition: powers and products.* A power with an integer exponent multiplies
at the precision of its base, and one with an exponent of its own type is
computed through a logarithm. A power of 8-bit numbers that the running program
computes is outside the subset where an overflow makes its result depend on how
it is computed. Two numbers of a special format have a product.
:::

:::readable MojoGrimoire.Interp.floatCompare (pin := MojoGrimoire.Core.FloatCmp.eval)
*Definition: comparisons.* Two numbers compare by value, and the two zeros are
equal. No comparison but `!=` holds when either operand is a NaN. A comparison
of 8-bit numbers that the running program computes is outside the subset.
:::

:::readable MojoGrimoire.Interp.floatSign MojoGrimoire.Interp.castNumber (pin := MojoGrimoire.Core.ScalarFloat.unary) (pin := MojoGrimoire.Core.Number.cast?)
*Definition: signs and conversions.* `-x` changes the sign of $`x`, a zero's
too, and `+x` is $`x`. A conversion gives the converted number. Where there is
none, as for `Int8(300.0)` or a NaN converted to an integer type, evaluating
the conversion is outside the subset.
:::

```pins
MojoGrimoire.Interp.floatArithmetic 5334594616076802367

MojoGrimoire.Interp.outsideByteFloat 10839719237883544009

MojoGrimoire.Core.FloatOp.evalStored? 5058048602851571342

MojoGrimoire.Core.FloatOp.evalRuntimeByte? 14137082992329176340

MojoGrimoire.Interp.floatBinary 3356413911112505341

MojoGrimoire.Core.ScalarFloat.powInt 11017504854948849051

MojoGrimoire.Core.ScalarFloat.powFloat? 15896109055199227159

MojoGrimoire.Core.SpecialFloat.mul? 8154639031935043998

MojoGrimoire.Interp.floatCompare 5635133669806548903

MojoGrimoire.Core.FloatCmp.eval 15273233520112403010

MojoGrimoire.Interp.floatSign 10490210801441570234

MojoGrimoire.Interp.castNumber 13028915623774052210

MojoGrimoire.Core.ScalarFloat.unary 10453115703318551052

MojoGrimoire.Core.Number.cast? 8603685692609129461
```
