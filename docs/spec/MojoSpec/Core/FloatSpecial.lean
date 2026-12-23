import VersoManual
import MojoGrimoire.Core.FloatSpecial
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Four-bit and exponent-only floating-point values" =>

:::moduleDocs
:::

One format stores small signed multiples of a half, including both
zeros. The other stores positive powers of two and has no zero.

:::readable MojoGrimoire.Core.SpecialFloatFormat MojoGrimoire.Core.SpecialFloatFormat.width MojoGrimoire.Core.SpecialFloatFormat.name MojoGrimoire.Core.SpecialFloatFormat.all MojoGrimoire.Core.SpecialFloatFormat.ofName? MojoGrimoire.Core.SpecialFloatFormat.ofDType?
`Float4_e2m1fn` has four bits and `Float8_e8m0fnu` has eight.
Each name in lower case gives its `DType` field. For example,
`Scalar[DType.float4_e2m1fn]` and `SIMD[DType.float4_e2m1fn, 1]`
denote `Float4_e2m1fn`. Only one lane is a scalar.
:::

:::readable MojoGrimoire.Core.SpecialFloat MojoGrimoire.Core.SpecialFloat.ofBits MojoGrimoire.Core.SpecialFloat.value (pin := MojoGrimoire.Core.FloatNumber.neg)
Use the low four or eight bits of an encoding. In the four-bit format
the high bit gives the sign. The remaining three bits, in increasing
order, select magnitudes `0`, `0.5`, `1`, `1.5`, `2`, `3`, `4` and `6`.
The two zeros have encodings `0` and `8`. All values are finite.

In the exponent-only format the byte $`b` gives $`2^{b-127}` for
$`0 \le b \le 254`. The least value is $`2^{-127}` and the greatest
is $`2^{127}`. The only remaining byte, `255`, denotes NaN.
:::

:::readable MojoGrimoire.Core.SpecialFloat.cast (pin := MojoGrimoire.Core.ScalarFloat.round) (pin := MojoGrimoire.Core.ScalarFloat.cast) (pin := MojoGrimoire.Core.FloatFormat.nan)
Conversion to an ordinary floating-point format goes through `Float32`.
Every finite value is exact in that intermediate format, including the
least power, a subnormal with bits `0x00400000`. The exponent-only NaN
widens to a `Float32` NaN with bits `0x7fffffff`.
:::

:::readable MojoGrimoire.Core.SpecialFloat.roundFour (pin := MojoGrimoire.Core.binaryExponent) (pin := MojoGrimoire.Core.nearestEven)
To round a four-bit magnitude, use the nearest value, choosing the
even encoding at a midpoint. For instance, `0.25` rounds to zero,
`0.75` rounds to one and `5` rounds to four. The spacing is a half up
to two, one from two to four, and two above four. Continue that last
spacing for the overflow test. At a magnitude of seven the even
choice would be eight, which is out of range.

If the rounded value is out of range, a decimal literal takes the
largest exponent with the fraction cleared, giving magnitude four.
Stored numbers and integer literals take magnitude six. Apply the
sign even when rounding to zero.
:::

:::readable MojoGrimoire.Core.SpecialFloat.ofFloat (pin := MojoGrimoire.Core.ScalarFloat.value) (pin := MojoGrimoire.Core.ScalarFloat.negative) (pin := MojoGrimoire.Core.ScalarFloat.cast) (pin := MojoGrimoire.Core.ScalarFloat.exponent) (pin := MojoGrimoire.Core.ScalarFloat.significand) (pin := MojoGrimoire.Core.FloatFormat.hiddenBit)
A stored finite floating-point number rounds to four bits at its
stored precision. Infinity and NaN give a four-bit zero with the sign
of the original encoding.

For the exponent-only format, convert to `Float32` and take the
magnitude. Infinity and NaN give NaN. For a finite value use the
least representable power at least as large as the magnitude,
clamping to the greatest power if necessary. Both zeros and all
magnitudes up to $`2^{-127}` give the least power. A larger `Float32`
subnormal gives $`2^{-126}`.
:::

:::readable MojoGrimoire.Core.SpecialFloat.ofDecimal (pin := MojoGrimoire.Core.ScalarFloat.ofDecimal)
A decimal literal rounds directly to four bits. For example,
`0.25000000000000001` rounds up to `0.5`. Storing that decimal in
`Float64` first would give exactly `0.25`, a tie that rounds to zero.
Both `7.0` and `1e309` convert directly to four.

An exponent-only decimal conversion first rounds the decimal to
`Float32`. In particular, `Float8_e8m0fnu(1.0)` gives one, and
`Float8_e8m0fnu(1.0000000596046448)` gives two.
:::

:::readable MojoGrimoire.Core.SpecialFloat.ofIntLiteral MojoGrimoire.Core.SpecialFloat.ofInt (pin := MojoGrimoire.Core.ScalarFloat.ofRuntimeInt) (pin := MojoGrimoire.Core.ScalarInt.toInt)
An integer literal rounds directly. In the four-bit format `7` gives
six. In the exponent-only format, zero gives the least power.
Round a nonzero magnitude to the nearer power of two, choosing the
higher at a midpoint. An exponent above 127 gives NaN. Thus the
literal `5` gives four and `-6` gives eight.

A stored integer contributes the value at its width and signedness,
converted to `Float32`. For example, `Float8_e8m0fnu(Int(5))` gives
eight because the stored value rounds upward to a power of two.
:::

:::readable MojoGrimoire.Core.SpecialFloat.abs MojoGrimoire.Core.SpecialFloat.mul? (pin := MojoGrimoire.Core.FloatNumber.mul) (pin := MojoGrimoire.Core.ScalarFloat.round)
Absolute value clears the four-bit sign and leaves an unsigned power
unchanged. Multiplication requires two values of the same format.
Form the product in `Float32`, then convert back. The four-bit
product has a negative sign exactly when the signs differ, including
a product that rounds to zero. For example, `-0.5` times `0.5` gives
negative zero. An overflowing four-bit product has magnitude six.

For powers of two, add the exponents. A sum below $`-127` gives the
least power. A sum above 127 overflows `Float32` to infinity and so
gives NaN. A NaN factor also gives NaN.
:::

:::readable MojoGrimoire.Core.FloatCmp.evalSpecial? (pin := MojoGrimoire.Core.FloatCmp.eval) (pin := MojoGrimoire.Core.FloatNumber.order?)
Comparisons require the same format on both sides. Finite values
compare in numerical order, with the two four-bit zeros equal.
With a NaN on either side only `!=` is true.
:::

:::readable MojoGrimoire.Core.SpecialFloat.render?
An exponent-only power prints as `2**` followed by its signed decimal
exponent, with no plus sign for a nonnegative exponent. For example,
one prints as `2**0` and one half as `2**-1`. NaN prints as `nan`.
A four-bit value has no direct printed form. Convert it to `Float32`
to print its value.
:::

```pins
MojoGrimoire.Core.SpecialFloatFormat 9403051498785229846

MojoGrimoire.Core.SpecialFloatFormat.width 13054015992279952998

MojoGrimoire.Core.SpecialFloatFormat.name 12282366246898415442

MojoGrimoire.Core.SpecialFloatFormat.all 13179911842670550333

MojoGrimoire.Core.SpecialFloatFormat.ofName? 6793688830941281465

MojoGrimoire.Core.SpecialFloatFormat.ofDType? 11309822413399918157

MojoGrimoire.Core.SpecialFloat 3097845363662735677

MojoGrimoire.Core.SpecialFloat.ofBits 4625259425817106196

MojoGrimoire.Core.SpecialFloat.value 7567613965140763545

MojoGrimoire.Core.FloatNumber.neg 5981978502572767588

MojoGrimoire.Core.SpecialFloat.cast 16533442326912299313

MojoGrimoire.Core.ScalarFloat.round 12273653294728195076

MojoGrimoire.Core.ScalarFloat.cast 12081445404907156817

MojoGrimoire.Core.FloatFormat.nan 2517712210517965190

MojoGrimoire.Core.SpecialFloat.roundFour 6978598099089613327

MojoGrimoire.Core.binaryExponent 2399307286565249700

MojoGrimoire.Core.nearestEven 548110924277582013

MojoGrimoire.Core.SpecialFloat.ofFloat 14037686184945277358

MojoGrimoire.Core.ScalarFloat.value 18372156414811768926

MojoGrimoire.Core.ScalarFloat.negative 13439169261927828915

MojoGrimoire.Core.ScalarFloat.exponent 7984290079580276565

MojoGrimoire.Core.ScalarFloat.significand 7501511965356117969

MojoGrimoire.Core.FloatFormat.hiddenBit 585086003353238072

MojoGrimoire.Core.SpecialFloat.ofDecimal 6717731031310699513

MojoGrimoire.Core.ScalarFloat.ofDecimal 135655897137932107

MojoGrimoire.Core.SpecialFloat.ofIntLiteral 6874975844183675286

MojoGrimoire.Core.SpecialFloat.ofInt 4291462022966066058

MojoGrimoire.Core.ScalarFloat.ofRuntimeInt 6172774768262771551

MojoGrimoire.Core.ScalarInt.toInt 3700864193637525134

MojoGrimoire.Core.SpecialFloat.abs 12187762000297322434

MojoGrimoire.Core.SpecialFloat.mul? 8154639031935043998

MojoGrimoire.Core.FloatNumber.mul 15371773127588889796

MojoGrimoire.Core.FloatCmp.evalSpecial? 11653468245465989851

MojoGrimoire.Core.FloatCmp.eval 15273233520112403010

MojoGrimoire.Core.FloatNumber.order? 18292138508246213183

MojoGrimoire.Core.SpecialFloat.render? 3466087691148734168
```
