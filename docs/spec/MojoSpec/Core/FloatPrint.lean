import VersoManual
import MojoGrimoire.Core.FloatPrint
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Printing floating-point numbers" =>

:::moduleDocs
:::

The spelling of a finite value depends on the precision used for printing.
It can have more digits than a decimal literal that produced the value.

:::readable MojoGrimoire.Core.FloatFormat.printFormat (pin := MojoGrimoire.Core.ScalarFloat.round) (pin := MojoGrimoire.Core.ScalarFloat.ofLiteral)
For `Float64` and the eight-bit formats, choose a decimal that rounds
back to the value in `Float64` precision. For `Float32`, `Float16`
and `BFloat16` use `Float32` precision. Widening to the precision used
for printing preserves the value exactly. For example, the number
$`2^{-16}` prints as `1.52587890625e-05` in `Float8_e5m2` and as
`1.5258789e-05` in `Float16`.

Use ordinary rounding to nearest with ties to even for this test.
A floating-point literal can follow a different rule at underflow.
The least positive `Float32` prints as `1e-45`, yet `Float32(1e-45)`
gives zero because the literal lies below that least value.
:::

:::readable MojoGrimoire.Core.shortestDigits MojoGrimoire.Core.ScalarFloat.shortest (pin := MojoGrimoire.Core.nearestEven) (pin := MojoGrimoire.Core.ScalarFloat.scale) (pin := MojoGrimoire.Core.ScalarFloat.significand)
For a positive magnitude, take the interval between the midpoints to
the preceding and following numbers at the precision used for printing.
Include the endpoints exactly when the binary significand is even.
At a power of two above the smallest normal, the distance to the lower
midpoint is half the distance to the upper one. At the largest finite
number, extend the last spacing by one step to find the upper midpoint.

Begin with one significant decimal digit. At each precision, try the
two multiples of the last decimal place that bound the magnitude.
If neither lies in the interval, add another digit. Otherwise take
the nearer one that belongs, choosing the even last digit in a tie.
At most seventeen digits suffice. Rounding up to ten at the first
digit gives one with the exponent increased by one.
:::

:::readable MojoGrimoire.Core.scientificDecimal MojoGrimoire.Core.plainDecimal MojoGrimoire.Core.ScalarFloat.render (pin := MojoGrimoire.Core.ScalarFloat.special?)
Use the exponent $`e` of the first digit of the chosen decimal.
For $`-4 \le e < 16`, write the number in plain notation. Insert
zeros as needed, and keep `.0` after an integer. Otherwise write one
digit before the point, omit the point if no digits follow, then
append `e`, an explicit sign and at least two exponent digits.
For example, $`10^{-4}` prints as `0.0001`, $`10^{-5}` as `1e-05`
and $`10^{16}` as `1e+16`.

A negative number begins with `-`. The zeros print as `0.0` and
`-0.0`. The infinities print as `inf` and `-inf`. Every NaN prints
as `nan`.
:::

```pins
MojoGrimoire.Core.FloatFormat.printFormat 7126682835864997071

MojoGrimoire.Core.ScalarFloat.round 11432510836529024296

MojoGrimoire.Core.ScalarFloat.ofLiteral 7962536426904258673

MojoGrimoire.Core.shortestDigits 15267362523937003905

MojoGrimoire.Core.ScalarFloat.shortest 2637046589330469096

MojoGrimoire.Core.nearestEven 7327148449409628832

MojoGrimoire.Core.ScalarFloat.scale 1115533253403131680

MojoGrimoire.Core.ScalarFloat.significand 992828832297570380

MojoGrimoire.Core.scientificDecimal 15697764716614730796

MojoGrimoire.Core.plainDecimal 9551181979219873595

MojoGrimoire.Core.ScalarFloat.render 13771997636410176978

MojoGrimoire.Core.ScalarFloat.special? 11753297919773330496
```
