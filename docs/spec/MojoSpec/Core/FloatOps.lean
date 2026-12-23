import VersoManual
import MojoGrimoire.Core.FloatOps
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Floating-point arithmetic" =>

:::moduleDocs
:::

An operation on floating literals can keep an exact value across
several steps. Stored arithmetic returns a value in the operand format.
The precision of the intermediate results depends on the operation.

:::readable MojoGrimoire.Core.FloatNumber.zero MojoGrimoire.Core.FloatNumber.isInfinite MojoGrimoire.Core.FloatNumber.add MojoGrimoire.Core.FloatNumber.mul MojoGrimoire.Core.FloatNumber.div (pin := MojoGrimoire.Core.FloatNumber.negative) (pin := MojoGrimoire.Core.FloatNumber.neg)
For finite operands and a nonzero divisor, use the rational sum, product
or quotient before any rounding. Subtraction adds the negated right
operand. A sum of opposite numbers gives positive zero. Adding two
negative zeros in stored arithmetic gives negative zero. A product or
quotient is negative when the signs differ, including when the result
is zero or an infinity.

* A NaN operand gives NaN. Adding opposite infinities also gives NaN.
  Otherwise an infinity in a sum determines the result.
* Zero times infinity gives NaN. Other products involving infinity
  give an infinity.
* Infinity divided by infinity and zero divided by zero give NaN.
  A finite number divided by infinity gives a signed zero. An infinity
  divided by a finite nonzero number gives an infinity. In stored
  arithmetic, a nonzero number divided by zero gives an infinity
  before rounding.
:::

:::readable MojoGrimoire.Core.FloatNumber.floor MojoGrimoire.Core.FloatNumber.trunc (pin := MojoGrimoire.Core.FloatNumber.truncate?)
Taking the floor rounds down to the nearest integer. Truncation rounds
toward zero. For example, $`-2.75` gives $`-3` by floor and $`-2` by
truncation. These operations preserve infinities, NaN and the sign of
zero. Truncation of a number strictly between minus one and zero gives
negative zero.
:::

:::readable MojoGrimoire.Core.FloatOp MojoGrimoire.Core.FloatOp.evalLiteral MojoGrimoire.Core.FloatOp.evalLiteral.quotient
Two floating literals use exact addition, subtraction, multiplication
and division. An integer literal can participate at its exact value.
For instance, `0.1 + 0.2 == 0.3` and `1.0 / 7.0 * 7.0 == 1.0` are true.
Adding two literal negative zeros gives positive zero.

For nonzero $`y`, `x // y` takes the floor of the exact quotient and
`x % y` subtracts the product of that floor and $`y` from $`x`. For example,
`-3.75 // 2.0` gives $`-2` and `-3.75 % 2.0` gives $`0.25`. With either
zero as the divisor, literal `/`, `//` and `%` all give NaN.
:::

:::readable MojoGrimoire.Core.FloatOp.evalRounded MojoGrimoire.Core.FloatOp.evalStored? (pin := MojoGrimoire.Core.ScalarFloat.round) (pin := MojoGrimoire.Core.ScalarFloat.ofLiteral) (pin := MojoGrimoire.Core.ScalarFloat.ofIntLiteral)
Stored operands must have the same type. A literal beside a stored
operand takes that type first, by the conversion for its kind of
literal. The result has the same type. A direct `+`, `-`, `*` or `/`
rounds the result once, to nearest with ties to even. For example,
adding stored `Float64` values of `0.1` and `0.2` gives
`0.30000000000000004`. For `//`, round the quotient before taking the
floor. A small negative quotient that rounds to negative zero therefore
gives negative zero.
:::

:::readable MojoGrimoire.Core.FloatNumber.remainder MojoGrimoire.Core.ScalarFloat.fusedMod? (pin := MojoGrimoire.Core.FloatNumber.trunc) (pin := MojoGrimoire.Core.FloatCmp.eval) (pin := MojoGrimoire.Core.FloatOp.evalStored?) (pin := MojoGrimoire.Core.ScalarFloat.round)
For a stored remainder `x % y`, round the quotient and truncate it
toward zero to get $`q`. Multiply $`q` by $`y`, round, then subtract
from $`x` and round again to get $`r`. If exactly one of the original
operands is less than zero and $`r` is nonzero, add $`y`. Otherwise
add positive zero. Round this last sum. In particular, an exact zero
remainder is positive even when the dividend is negative.

For `Float32` and `Float64` the product and subtraction always round
separately. With `1.0` and `0.1` the quotient rounds to ten and the
product rounds back to one, so the remainder is zero. The same holds
for `1.0` and `-0.1`, since a zero difference needs no adjustment.
With `1.0` and `0.375` the quotient truncates to two and the remainder
is `0.25`.

The rounding of the product matters. Fusing the two steps would
keep the product exact until the subtraction and round $`x-qy` once.
With `1.0` and `0.1` this would leave $`-2^{-26}` in `Float32` and
$`-2^{-54}` in `Float64`.
:::

:::readable MojoGrimoire.Core.FloatOp.evalRuntimeBFloat16? (pin := MojoGrimoire.Core.ScalarFloat.runtimeBFloat16) (pin := MojoGrimoire.Core.FloatNumber.remainder)
In a run-time operation on `BFloat16` operands, a rounding step can
first give a `Float32` result and then convert back to `BFloat16`.
The conversion takes a subnormal `Float32` to signed zero. For instance,
adding the smallest positive `BFloat16` to itself gives twice that value
by direct rounding and zero through this conversion.

A remainder using this rule keeps the product exact until subtraction.
With operands `1.0` and `0.1`, the divisor stored in `BFloat16` is
$`205/2048`. The quotient rounds to ten. Rounding the product separately
would give one, but subtracting the exact product from one gives
$`-1/1024`.
:::

:::readable MojoGrimoire.Core.ScalarFloat.runtimeByteUnary? MojoGrimoire.Core.FloatOp.evalRuntimeByte? (pin := MojoGrimoire.Core.ScalarFloat.cast)
There is also a run-time operation on eight-bit numbers that widens
the operands to `Float32`, performs `+`, `-`, `*` or `/` at that precision,
then converts back to the original format with saturation. Unary minus
can likewise widen, negate and convert back. Unary plus keeps the
original bits.

For example, the product of `448` and `2` in `Float8_e4m3fn` gives NaN
by direct rounding and `448` by widening and converting back. In
`Float8_e5m2`, negating positive infinity directly gives negative
infinity and negating it through the wider format gives `-57344`.
:::

```pins
MojoGrimoire.Core.FloatNumber.zero 2084810518039453573

MojoGrimoire.Core.FloatNumber.isInfinite 18153986313762861745

MojoGrimoire.Core.FloatNumber.add 7396613568744252069

MojoGrimoire.Core.FloatNumber.mul 15371773127588889796

MojoGrimoire.Core.FloatNumber.div 9378715322203785574

MojoGrimoire.Core.FloatNumber.negative 17438740141439647859

MojoGrimoire.Core.FloatNumber.neg 5981978502572767588

MojoGrimoire.Core.FloatNumber.floor 4667412861529815935

MojoGrimoire.Core.FloatNumber.trunc 2772416430458022421

MojoGrimoire.Core.FloatNumber.truncate? 293652479579470427

MojoGrimoire.Core.FloatOp 12557325195525917190

MojoGrimoire.Core.FloatOp.evalLiteral 7360747101960458692

MojoGrimoire.Core.FloatOp.evalLiteral.quotient 9089439459402030100

MojoGrimoire.Core.FloatOp.evalRounded 5868649287421332762

MojoGrimoire.Core.FloatOp.evalStored? 5058048602851571342

MojoGrimoire.Core.ScalarFloat.round 12273653294728195076

MojoGrimoire.Core.ScalarFloat.ofLiteral 8227217629862595498

MojoGrimoire.Core.ScalarFloat.ofIntLiteral 11539429923564192442

MojoGrimoire.Core.FloatNumber.remainder 7620180096057050371

MojoGrimoire.Core.ScalarFloat.fusedMod? 8797050287215519590

MojoGrimoire.Core.FloatCmp.eval 15273233520112403010

MojoGrimoire.Core.FloatOp.evalRuntimeBFloat16? 3587814093975198040

MojoGrimoire.Core.ScalarFloat.runtimeBFloat16 880342472479852467

MojoGrimoire.Core.ScalarFloat.runtimeByteUnary? 13415045377646589559

MojoGrimoire.Core.FloatOp.evalRuntimeByte? 14137082992329176340

MojoGrimoire.Core.ScalarFloat.cast 12081445404907156817
```
