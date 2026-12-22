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
MojoGrimoire.Interp.floatArithmetic 3860454589509665852

MojoGrimoire.Interp.outsideByteFloat 15031040391422118515

MojoGrimoire.Core.FloatOp.evalStored? 6681467819249665240

MojoGrimoire.Core.FloatOp.evalRuntimeByte? 13136143188392237323

MojoGrimoire.Interp.floatBinary 10352426500652591883

MojoGrimoire.Core.ScalarFloat.powInt 4761236502066396808

MojoGrimoire.Core.ScalarFloat.powFloat? 13710591464757365532

MojoGrimoire.Core.SpecialFloat.mul? 4769565728607171943

MojoGrimoire.Interp.floatCompare 608566408564782065

MojoGrimoire.Core.FloatCmp.eval 13733097957179511909

MojoGrimoire.Interp.floatSign 18161990022393004249

MojoGrimoire.Interp.castNumber 16722398551294048233

MojoGrimoire.Core.ScalarFloat.unary 6895262459250697468

MojoGrimoire.Core.Number.cast? 5421050068149660102
```
