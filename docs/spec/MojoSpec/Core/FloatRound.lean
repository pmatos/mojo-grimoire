import VersoManual
import MojoGrimoire.Core.FloatRound
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Rounding and numeric conversions" =>

:::moduleDocs
:::

A floating-point literal, an integer literal and a stored number can
produce different results in the same format. For example, converting
$`700` to `Float8_e4m3fn` gives $`256` from `700.0`, NaN from `700`
and $`448` from a stored `Int`.

:::readable MojoGrimoire.Core.nearestEven MojoGrimoire.Core.binaryExponent MojoGrimoire.Core.FloatFormat.roundedMagnitude (pin := MojoGrimoire.Core.FloatFormat.bias) (pin := MojoGrimoire.Core.FloatFormat.fractionBits)
To round a nonzero magnitude $`x`, find the integer $`a` for which
$`2^a \le x < 2^{a+1}`. Let $`b` be the exponent bias and $`p`
the number of fraction bits. The spacing at $`x` is
$`2^{\max(a,1-b)-p}`. Divide by the spacing and round the quotient
to the nearest integer, choosing an even integer in a tie. A carry
out of the significand increments the exponent. The spacing remains
constant from zero through the first group of normal values.
If $`a+b < -p`, the magnitude is below half that spacing and rounds
to zero. The midpoint itself rounds to zero by the tie rule.
:::

:::readable MojoGrimoire.Core.FloatFormat.pack MojoGrimoire.Core.FloatFormat.nan MojoGrimoire.Core.FloatFormat.overflow MojoGrimoire.Core.ScalarFloat.round MojoGrimoire.Core.ScalarFloat.ofIntLiteral (pin := MojoGrimoire.Core.FloatFormat.maxFinite) (pin := MojoGrimoire.Core.FloatFormat.hasInfinity) (pin := MojoGrimoire.Core.FloatFormat.unsignedZero)
Ordinary rounding keeps the sign and uses the nearest magnitude.
The sign bit is clear on zero if the format has only one zero.
If rounding carries beyond the greatest finite magnitude, the result
is an infinity of the given sign, or NaN in a format without infinities.
An integer literal rounds directly by this rule. In a saturating
conversion, both an overflowing magnitude and an infinity give the
largest finite magnitude with the same sign.

An infinity has all exponent bits set and a zero fraction. The NaN
encoding used for a literal has all exponent and fraction bits set,
except in a format with a single zero, where it has only the sign bit
set.
:::

:::readable MojoGrimoire.Core.ScalarFloat.ofLiteral MojoGrimoire.Core.ScalarFloat.ofDecimal (pin := MojoGrimoire.Core.FloatFormat.roundedMagnitude) (pin := MojoGrimoire.Core.FloatFormat.topExponent)
A decimal floating-point literal has an exact magnitude $`m 10^e`.
Rounding to nearest applies even between zero and the least positive
subnormal. For `Float8_e4m3fn` the midpoint is `0.0009765625`, which
rounds to zero. Increasing the literal to `0.0009765626` gives
`0.001953125`.

A negative nonzero literal keeps its sign bit even if the magnitude
rounds to zero. In a format with a single zero this gives NaN. An
exact `-0.0` in such a format gives zero.

Even when all exponent bits become one, retain the rounded fraction.
If the exponent would need another bit, set all exponent bits to one
and clear the fraction. Read the resulting encoding in the destination
format. For example, `Float16(65520.0)` gives infinity, `Float16(70000.0)`
gives NaN and `Float16(1000000.0)` gives infinity.
:::

:::readable MojoGrimoire.Core.ScalarFloat.cast MojoGrimoire.Core.ScalarFloat.ofInt (pin := MojoGrimoire.Core.FloatFormat.overflow) (pin := MojoGrimoire.Core.ScalarFloat.round)
A cast to the same format keeps every bit. A direct conversion to
`Float64`, `Float32`, `Float16` or `BFloat16` rounds the stored value
to the destination precision. A cast to a different eight-bit format
uses `Float32` precision first, then rounds with saturation. A stored
integer uses its mathematical value.

For a direct cast to `BFloat16`, round a finite operand once, to
nearest with ties to even. This applies equally to local variables,
arguments and values in a loop. A `Float64` of `1.0039062500000002`
rounds up to `1.0078125`. Storing that input in a `Float32` first
gives exactly `1.00390625`, a midpoint that rounds to `1.0`.

Keep the sign and any representable subnormal result. For example,
the `Float32` value of `-2.890493e-39` rounds to the `BFloat16`
value $`-31 \times 2^{-133}`.
:::

:::readable MojoGrimoire.Core.ScalarFloat.castNaN (pin := MojoGrimoire.Core.FloatFormat.nan) (pin := MojoGrimoire.Core.FloatFormat.hasInfinity) (pin := MojoGrimoire.Core.FloatFormat.unsignedZero)
When a constant NaN changes format, align the high ends of the fraction
fields, dropping low bits or appending zeros. Set the high bit of the
new fraction, the quiet bit. Keep the sign unless the source has only
one zero, in which case clear it. For `Float8_e5m2`, the second highest
source fraction bit thus selects a magnitude of `0x7e` or `0x7f`.

Two destination rules take precedence. A format with a single zero
always uses `0x80` for NaN. A constant cast to `Float8_e4m3fn` uses
magnitude `0x7f` and keeps the original sign bit, even from a format
with a single zero.

At run time a NaN cast to a different eight-bit format gives `0x80`
for a format with a single zero and `0x7f` otherwise. A NaN widened
from eight bits has only the quiet bit set in its fraction. The sign
rule for widening stays the same. Between wider formats, use the
constant rule with two exceptions. Widening `BFloat16` to `Float32`
appends sixteen zeros, leaving the quiet bit unchanged. Narrowing
`Float64` to `BFloat16` uses the run-time rule below.
:::

:::readable MojoGrimoire.Core.ScalarFloat.runtimeBFloat16 MojoGrimoire.Core.ScalarFloat.ofRuntimeInt (pin := MojoGrimoire.Core.ScalarInt.toInt)
Widened arithmetic can use a separate narrowing step to `BFloat16`.
On a `Float32` input this takes a subnormal to signed zero. For
comparison, the two-step calculation on a `Float64` input rounds
first to `Float32`, then to `BFloat16`, keeping subnormals in this
second rounding. A `Float64` NaN retains its sign and takes a fraction
with only the quiet bit set. Other inputs follow the run-time NaN
rule or round directly.

A run-time integer conversion to `BFloat16` rounds the integer to
`Float32` first. For instance, $`33685505` lies one above the
midpoint between two `BFloat16` numbers. A direct conversion rounds it
up. Rounding first to `Float32` places it on the midpoint, so the final
rounding selects the lower, even neighbour.
:::

:::readable MojoGrimoire.Core.ScalarFloat.toIntIfFits? (pin := MojoGrimoire.Core.FloatNumber.truncate?) (pin := MojoGrimoire.Core.ScalarInt.ofInt) (pin := MojoGrimoire.Core.ScalarInt.toInt)
For a conversion to an integer, the representable result is the
integer obtained by truncating toward zero, provided it lies in the
destination range. For example, $`-128.75` gives $`-128` in `Int8`.
An eight-bit floating-point number has no direct conversion to an
integer. This rule gives no integer result for non-finite inputs or
when the truncated value is outside the destination range.
:::

```pins
MojoGrimoire.Core.nearestEven 548110924277582013

MojoGrimoire.Core.binaryExponent 2399307286565249700

MojoGrimoire.Core.FloatFormat.roundedMagnitude 15987130336448362700

MojoGrimoire.Core.FloatFormat.bias 6762959250242839378

MojoGrimoire.Core.FloatFormat.fractionBits 5137843043739618561

MojoGrimoire.Core.FloatFormat.pack 6972481147608972761

MojoGrimoire.Core.FloatFormat.nan 2517712210517965190

MojoGrimoire.Core.FloatFormat.overflow 12459776513505557878

MojoGrimoire.Core.ScalarFloat.round 12273653294728195076

MojoGrimoire.Core.ScalarFloat.ofIntLiteral 11539429923564192442

MojoGrimoire.Core.FloatFormat.maxFinite 9759899685804441055

MojoGrimoire.Core.FloatFormat.hasInfinity 6102332242686710124

MojoGrimoire.Core.FloatFormat.unsignedZero 2387890739040014907

MojoGrimoire.Core.ScalarFloat.ofLiteral 8227217629862595498

MojoGrimoire.Core.ScalarFloat.ofDecimal 135655897137932107

MojoGrimoire.Core.FloatFormat.topExponent 16759660527661073722

MojoGrimoire.Core.ScalarFloat.cast 12081445404907156817

MojoGrimoire.Core.ScalarFloat.ofInt 8241367595390293542

MojoGrimoire.Core.ScalarFloat.castNaN 13167940430329932490

MojoGrimoire.Core.ScalarFloat.runtimeBFloat16 880342472479852467

MojoGrimoire.Core.ScalarFloat.ofRuntimeInt 6172774768262771551

MojoGrimoire.Core.ScalarInt.toInt 3700864193637525134

MojoGrimoire.Core.ScalarFloat.toIntIfFits? 14005431925818654079

MojoGrimoire.Core.FloatNumber.truncate? 293652479579470427

MojoGrimoire.Core.ScalarInt.ofInt 693476954959724768
```
