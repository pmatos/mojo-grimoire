import VersoManual
import MojoGrimoire.Core.FloatPowerInt
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Integer powers of floating-point numbers" =>

:::moduleDocs
:::

Raising a floating-point number to an integer power preserves its type.
A floating literal used as the base first becomes a `Float64`. For
example, `0.1 ** 2` gives `0.010000000000000002`.

:::readable MojoGrimoire.Core.FloatPowerMode MojoGrimoire.Core.FloatPowerMode.round (pin := MojoGrimoire.Core.ScalarFloat.round) (pin := MojoGrimoire.Core.ScalarFloat.cast) (pin := MojoGrimoire.Core.ScalarFloat.runtimeBFloat16)
Each multiplication or division returns to the precision of the base.
Direct rounding uses the nearest value, breaking ties toward even.
Widened arithmetic for a byte format or `BFloat16` first rounds to
`Float32`. Conversion back saturates a byte result and takes a
subnormal `Float32` to signed zero for `BFloat16`.

For a local byte value, use direct rounding for the fourth power of
the largest finite value and the reciprocal of positive zero. Both give
positive infinity in `Float8_e5m2` and NaN in `Float8_e4m3fn`,
`Float8_e4m3fnuz` and `Float8_e5m2fnuz`.

When the maximum and positive zero come from a list indexed in a
loop, both powers use widened arithmetic and saturate to the maximum.
The seventeenth power of the local maximum also saturates. For example,
in `Float8_e4m3fn` the widened square of `448` saturates to `448`, so
each subsequent squaring gives `448` again.
:::

:::readable MojoGrimoire.Core.ScalarFloat.powInt (pin := MojoGrimoire.Core.ScalarInt.toInt) (pin := MojoGrimoire.Core.ScalarInt.ofInt) (pin := MojoGrimoire.Core.FloatNumber.literalPlus) (pin := MojoGrimoire.Core.FloatNumber.mul) (pin := MojoGrimoire.Core.FloatNumber.div) (pin := MojoGrimoire.Core.FloatPowerMode.round)
An integer literal exponent takes type `Int`. A stored integer exponent
keeps its own width and signedness. For instance, for a `Float64` base
of two, the literal exponent `18446744073709551615` has the `Int`
value $`-1` and yields one half. The same number stored in `UInt64`
is positive and gives positive infinity.

Start with a result of one and a factor equal to the base. Read the
bits of the exponent's absolute value, least significant first. For
each set bit, multiply the result by the current factor. Before each
next bit, square the factor. A zero exponent gives one, even for zero
or NaN as the base.

A negative exponent takes the reciprocal after these multiplications.
For example, `Float16(2) ** -16` gives zero because the positive
power has already rounded to infinity.

For a `BFloat16` base and exponents `1` and `-1`, keep representable
subnormal inputs and results with their sign. The first power of
$`2^{-127}` is unchanged and its reciprocal is $`2^{127}`. The
reciprocal of $`2^{127}` is the subnormal $`2^{-127}`, which a
widened division followed by conversion to signed zero would lose.
:::

```pins
MojoGrimoire.Core.FloatPowerMode 10750157163560175694

MojoGrimoire.Core.FloatPowerMode.round 12633514521108091953

MojoGrimoire.Core.ScalarFloat.round 7201791893754255254

MojoGrimoire.Core.ScalarFloat.cast 6985833416820160992

MojoGrimoire.Core.ScalarFloat.runtimeBFloat16 2013227048449548065

MojoGrimoire.Core.ScalarFloat.powInt 4761236502066396808

MojoGrimoire.Core.ScalarInt.toInt 93398371874646702

MojoGrimoire.Core.ScalarInt.ofInt 3646812168337981020

MojoGrimoire.Core.FloatNumber.literalPlus 16673529543300810130

MojoGrimoire.Core.FloatNumber.mul 2456655468947488136

MojoGrimoire.Core.FloatNumber.div 1625199520908833931
```
