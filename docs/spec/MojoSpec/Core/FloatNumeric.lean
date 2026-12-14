import VersoManual
import MojoGrimoire.Core.FloatNumeric
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Floating-point signs and comparisons" =>

:::moduleDocs
:::

The sign of a floating-point zero matters for some arithmetic, even
though the two zeros compare equal.

:::readable MojoGrimoire.Core.FloatNumber.isNaN MojoGrimoire.Core.FloatNumber.isNegativeZero MojoGrimoire.Core.FloatNumber.isNormalLiteral MojoGrimoire.Core.FloatNumber.negative
A floating-point literal can be a rational number, negative zero,
an infinity or NaN. The literal predicates `is_nan()` and `is_neg_zero()`
identify NaN and negative zero respectively. The normal literal category
includes all rational values, even positive zero and numbers outside
the finite range of `Float64`. It excludes the separate negative zero.
This category is independent of the distinction between normal and
subnormal stored values.

Negative finite values, negative zero and negative infinity carry
a negative sign. NaN has no numerical sign, although its encoding can
have a sign bit.
:::

:::readable MojoGrimoire.Core.FloatNumber.neg MojoGrimoire.Core.FloatNumber.literalPlus MojoGrimoire.Core.FloatNumber.literalBool (pin := MojoGrimoire.Core.ScalarFloat.ofLiteral) (pin := MojoGrimoire.Core.FloatNumber.toBool)
Unary minus negates a literal exactly, interchanging the signs of zero
and infinity and leaving NaN a NaN. Unary plus gives a floating literal
its default type, `Float64`. For example, `-1.0 / 0.0` is a division
of literals and gives NaN. In `+1.0 / 0.0`, the left operand has type
`Float64` and the result is positive infinity.

A condition tests the exact literal. Both zeros are false and all other
values are true. Explicit conversion with `Bool` tests the value after
conversion to `Float64`. Thus `1e-500` is true in a condition, while
`Bool(1e-500)` is false because `Float64(1e-500)` is zero.
:::

:::readable MojoGrimoire.Core.ScalarFloat.unary (pin := MojoGrimoire.Core.FloatFormat.unsignedZero)
Unary plus on a stored value preserves its type and bits. A direct
unary minus reverses the sign bit. In a format with a single zero, the
two encodings with zero magnitude denote zero and NaN. Negating either
of those values preserves its encoding.
:::

:::readable MojoGrimoire.Core.FloatNumber.order? MojoGrimoire.Core.FloatCmp MojoGrimoire.Core.FloatCmp.eval MojoGrimoire.Core.FloatCmp.evalStored?
Two literal numbers compare at their exact values. Stored operands
compare in a common format, after conversion of any literal operand.
A pair of different stored formats has no such comparison. For example,
`1.0 < 1.0001` is true, while `Float16(1) < 1.0001` is false because
both operands become one.

Negative infinity precedes every finite value, and positive infinity
follows every finite value. Infinities of equal sign compare equal.
Finite values follow their rational order, with the two zeros equal.
For an ordered pair, `==`, `!=`, `<`, `<=`, `>` and `>=` have their
usual meanings. A pair containing NaN is unordered, even if both
operands are the same NaN. Only `!=` is true for such a pair.
:::

```pins
MojoGrimoire.Core.FloatNumber.isNaN 14959449159521338811

MojoGrimoire.Core.FloatNumber.isNegativeZero 18443676792909428515

MojoGrimoire.Core.FloatNumber.isNormalLiteral 3097749324077221094

MojoGrimoire.Core.FloatNumber.negative 2454518145066759341

MojoGrimoire.Core.FloatNumber.neg 14383977424801570455

MojoGrimoire.Core.FloatNumber.literalPlus 16673529543300810130

MojoGrimoire.Core.FloatNumber.literalBool 12396212847574904122

MojoGrimoire.Core.ScalarFloat.ofLiteral 7962536426904258673

MojoGrimoire.Core.FloatNumber.toBool 6942179838380181548

MojoGrimoire.Core.ScalarFloat.unary 6895262459250697468

MojoGrimoire.Core.FloatFormat.unsignedZero 151131325503398934

MojoGrimoire.Core.FloatNumber.order? 1949584794913624300

MojoGrimoire.Core.FloatCmp 10585753138052919872

MojoGrimoire.Core.FloatCmp.eval 13733097957179511909

MojoGrimoire.Core.FloatCmp.evalStored? 5036743865273760518
```
