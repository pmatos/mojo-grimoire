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
For `Float64` and the four ordinary eight-bit formats, choose a decimal
that rounds back to the value in `Float64` precision. For `Float32`, `Float16`
and `BFloat16` use `Float32` precision. Widening to the precision used
for printing preserves the value exactly. For example, the number
$`2^{-16}` prints as `1.52587890625e-05` in `Float8_e5m2` and as
`1.5258789e-05` in `Float16`.

Use ordinary rounding to nearest with ties to even for this test.
The least positive `Float32` prints as `1e-45`. This decimal lies
between half that value and the value itself, so `Float32(1e-45)`
rounds back to the least positive `Float32`.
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
MojoGrimoire.Core.FloatFormat.printFormat 12651425766241052912

MojoGrimoire.Core.ScalarFloat.round 12273653294728195076

MojoGrimoire.Core.ScalarFloat.ofLiteral 8227217629862595498

MojoGrimoire.Core.shortestDigits 11083943955999573999

MojoGrimoire.Core.ScalarFloat.shortest 16078390202886315349

MojoGrimoire.Core.nearestEven 548110924277582013

MojoGrimoire.Core.ScalarFloat.scale 13052453860219651985

MojoGrimoire.Core.ScalarFloat.significand 7501511965356117969

MojoGrimoire.Core.scientificDecimal 5715971302121652703

MojoGrimoire.Core.plainDecimal 10983466013315524739

MojoGrimoire.Core.ScalarFloat.render 14657606400686307450

MojoGrimoire.Core.ScalarFloat.special? 8865289094681529727
```
