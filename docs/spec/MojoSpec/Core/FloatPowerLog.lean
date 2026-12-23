import VersoManual
import MojoGrimoire.Core.FloatPowerLog
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Logarithms for powers" =>

:::moduleDocs
:::

A power with a fractional exponent uses a natural logarithm. The
calculation splits a positive base into a power of two and a factor near
one. Approximating the logarithm of that factor keeps the polynomial
argument small.

:::readable MojoGrimoire.Core.FloatPower.working MojoGrimoire.Core.FloatPower.rounded MojoGrimoire.Core.FloatPower.fused MojoGrimoire.Core.FloatPower.coefficients MojoGrimoire.Core.FloatPower.polynomial (pin := MojoGrimoire.Core.ScalarFloat.round) (pin := MojoGrimoire.Core.FloatNumber.mul) (pin := MojoGrimoire.Core.FloatNumber.add)
The working precision is `Float64` for a `Float64` base and `Float32`
for the other bases. Round each coefficient to this precision before
using it. Evaluate a polynomial starting from its leading coefficient.
For each successive coefficient $`c` in descending degree order,
replace the accumulator $`a` by $`ax+c`, where $`x` is the argument.
Use a fused multiply-add, rounding once after the addition. Rounding
is to nearest with ties to even.
:::

:::readable MojoGrimoire.Core.FloatPower.logTwoHigh MojoGrimoire.Core.FloatPower.logTwoLow MojoGrimoire.Core.FloatPower.reduceLog (pin := MojoGrimoire.Core.ScalarFloat.significand) (pin := MojoGrimoire.Core.ScalarFloat.scale)
Write $`x=2^k(1+z)`. Normalize the significand to a fraction between
one half inclusive and one exclusive. If it is below the rounded value
of $`\sqrt{1/2}`, double it and reduce $`k` by one. Subtract one from
the resulting fraction to get $`z`. This also applies to subnormals.

The logarithm of two has a leading part $`H`, the rounded value of
`0.693147180369123816490`. At double precision there is also a low part
$`L`, the rounded value of `1.90821492927058770002e-10`.
:::

:::readable MojoGrimoire.Core.FloatPower.logSingle (pin := MojoGrimoire.Core.FloatPower.fused) (pin := MojoGrimoire.Core.FloatPower.polynomial) (pin := MojoGrimoire.Core.FloatPower.logTwoHigh)
At single precision use a degree-eight polynomial in $`z`. Multiply
the result by $`z^3`. Round the square, the cube and this product
separately. Subtract half the rounded square in a fused operation,
then add $`z` and round. Finally add $`kH` with one fused operation.
:::

:::readable MojoGrimoire.Core.FloatPower.logDouble (pin := MojoGrimoire.Core.FloatPower.logTwoLow) (pin := MojoGrimoire.Core.FloatPower.polynomial) (pin := MojoGrimoire.Core.FloatPower.fused)
At double precision let $`s=z/(2+z)` and $`h=z^2/2`. Use two
polynomials in $`s^4`. Multiply the cubic by $`s^2` and the quadratic
by $`s^4`. Call the sum of these two contributions $`p`. The correction
is $`s(h+p)`. Combine it with $`kL`, subtract the sum from $`h`,
then subtract that difference from $`z`. Finally add $`kH` with a
fused multiply-add.

Round the intermediate results separately. In particular, for a
fractional power round the quadratic's contribution before adding it
to the cubic's contribution to $`p`. Also round $`s(h+p)` before
adding it to the rounded $`kL`. A contracted calculation would keep
each of these two products exact until the addition.
:::

:::readable MojoGrimoire.Core.FloatPower.logWide (pin := MojoGrimoire.Core.FloatPower.reduceLog) (pin := MojoGrimoire.Core.FloatPower.logSingle) (pin := MojoGrimoire.Core.FloatPower.logDouble) (pin := MojoGrimoire.Core.ScalarFloat.special?)
The result is in the working precision. For example, at `Float64`
precision the logarithm of `2.5` is `0.9162907318741551`. Either
zero gives negative infinity. A negative input or NaN gives NaN.
Positive infinity gives positive infinity.
:::

```pins
MojoGrimoire.Core.FloatPower.working 17281508347234868158

MojoGrimoire.Core.FloatPower.rounded 11530749558347445859

MojoGrimoire.Core.FloatPower.fused 10165746925892842076

MojoGrimoire.Core.FloatPower.coefficients 4268198080249786213

MojoGrimoire.Core.FloatPower.polynomial 7687825571255947209

MojoGrimoire.Core.ScalarFloat.round 12273653294728195076

MojoGrimoire.Core.FloatNumber.mul 15371773127588889796

MojoGrimoire.Core.FloatNumber.add 7396613568744252069

MojoGrimoire.Core.FloatPower.logTwoHigh 3438132901248350429

MojoGrimoire.Core.FloatPower.logTwoLow 16238268866801184971

MojoGrimoire.Core.FloatPower.reduceLog 13859530782667034774

MojoGrimoire.Core.ScalarFloat.significand 7501511965356117969

MojoGrimoire.Core.ScalarFloat.scale 13052453860219651985

MojoGrimoire.Core.FloatPower.logSingle 12727930940971781314

MojoGrimoire.Core.FloatPower.logDouble 7385589347159555557

MojoGrimoire.Core.FloatPower.logWide 8009448826791213662

MojoGrimoire.Core.ScalarFloat.special? 8865289094681529727
```
