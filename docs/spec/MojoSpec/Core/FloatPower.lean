import VersoManual
import MojoGrimoire.Core.FloatPower
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Floating-point exponents" =>

:::moduleDocs
:::

The stored exponent determines whether to use integer powers or a
logarithm and an exponential. Rounding a literal can change which
calculation applies.

:::readable MojoGrimoire.Core.FloatPower.expLog (pin := MojoGrimoire.Core.FloatPower.logWide) (pin := MojoGrimoire.Core.FloatPower.logDouble) (pin := MojoGrimoire.Core.FloatPower.expWide) (pin := MojoGrimoire.Core.FloatPowerMode.round) (pin := MojoGrimoire.Core.FloatNumber.mul)
The logarithmic calculation for $`x` raised to $`y` is
$`\exp(y\log x)`. Store the logarithm in the base format before
multiplication. Store the product in that format before taking the
exponential, then return the exponential in the same format.

For example, `1.75 ** 0.5` gives `1.3228756555322954`. With the base
stored in `Float16` the result is `1.3232422`, and in `BFloat16`
it is `1.3203125`. The logarithm and exponential in both narrower
formats use `Float32` working precision.

For fractional `Float64` powers, round the two products in the
logarithm separately before adding them to the other terms. With
base `2.610895914032238` and exponent `0.5`, this gives
`1.6158266967816315`, whether the base comes from a literal or a
list element. Contracting both products with the additions would
give `1.6158266967816313`.
:::

:::readable MojoGrimoire.Core.ScalarFloat.powFloat? (pin := MojoGrimoire.Core.FloatNumber.literalPlus) (pin := MojoGrimoire.Core.ScalarFloat.ofLiteral) (pin := MojoGrimoire.Core.ScalarFloat.powInt) (pin := MojoGrimoire.Core.FloatPower.expLog) (pin := MojoGrimoire.Core.FloatNumber.truncate?) (pin := MojoGrimoire.Core.FloatNumber.isInfinite) (pin := MojoGrimoire.Core.FloatCmp.eval) (pin := MojoGrimoire.Core.FloatPowerMode.round) (pin := MojoGrimoire.Core.FloatPower.clampExp)
A stored floating-point exponent must have the same type as the base.
This form applies to `Float64`, `Float32`, `Float16` and `BFloat16`.
A floating literal base becomes `Float64`. A floating literal exponent
takes the base type. For example, `Float16(-1) ** 2049.0` gives one
because the exponent rounds to `2048`, whereas `Float16(-1) ** 2049`
gives minus one.

A small positive literal can round up to the least positive value.
For example, `Float32(0.0) ** 1e-45` gives zero and
`Float32(0.0) ** -1e-45` gives positive infinity.

* For an integral exponent $`y` with $`|y| < 2^{31}`, use the integer
  power with the corresponding `Int32` value. Thus for a `BFloat16`
  base of $`2^{-127}`, the powers with exponents `1.0` and `-1.0`
  give $`2^{-127}` and $`2^{127}` respectively.
* For other integral exponents and for infinities, use the logarithmic
  calculation on the magnitude of the base. A magnitude of one stays
  one, and NaN stays NaN. For a finite odd exponent restore the sign
  of the base, even at zero. Thus `(-0.0) ** 2147483649.0` gives
  negative zero.
* For fractional exponents and NaN, a base that compares less than
  zero gives NaN. Test the stored value, including any `BFloat16`
  subnormal. In particular, raising $`-2^{-127}` to `0.5` gives NaN.
  Rounding that base to signed zero for the comparison would lose
  the negative case. For a base that does not compare below zero,
  use the logarithmic calculation. The exponential of a NaN argument
  selects the upper endpoint and gives positive infinity. For example,
  raising one to NaN gives positive infinity.

The magnitude cutoff matters. For the `Float64` base `1.0000000001`,
the floating exponent `2147483648.0` gives `1.239549965332011`.
The integer exponent `2147483648` instead gives `1.2395499643762953`.
:::

```pins
MojoGrimoire.Core.FloatPower.expLog 10649493816356628163

MojoGrimoire.Core.FloatPower.logWide 8009448826791213662

MojoGrimoire.Core.FloatPower.logDouble 7385589347159555557

MojoGrimoire.Core.FloatPower.expWide 5338750887424523519

MojoGrimoire.Core.FloatPowerMode.round 18049482347300079931

MojoGrimoire.Core.FloatNumber.mul 15371773127588889796

MojoGrimoire.Core.ScalarFloat.powFloat? 15896109055199227159

MojoGrimoire.Core.FloatNumber.literalPlus 15866990083564114867

MojoGrimoire.Core.ScalarFloat.ofLiteral 8227217629862595498

MojoGrimoire.Core.ScalarFloat.powInt 11017504854948849051

MojoGrimoire.Core.FloatNumber.truncate? 293652479579470427

MojoGrimoire.Core.FloatNumber.isInfinite 18153986313762861745

MojoGrimoire.Core.FloatCmp.eval 15273233520112403010

MojoGrimoire.Core.FloatPower.clampExp 14348744904663297725
```
