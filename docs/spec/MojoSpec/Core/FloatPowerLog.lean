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
MojoGrimoire.Core.FloatPower.working 7762737465204120347

MojoGrimoire.Core.FloatPower.rounded 991789462976034651

MojoGrimoire.Core.FloatPower.fused 2438314649404995040

MojoGrimoire.Core.FloatPower.coefficients 5818186718176088644

MojoGrimoire.Core.FloatPower.polynomial 8752222368943743764

MojoGrimoire.Core.ScalarFloat.round 7201791893754255254

MojoGrimoire.Core.FloatNumber.mul 2456655468947488136

MojoGrimoire.Core.FloatNumber.add 4554293446105836296

MojoGrimoire.Core.FloatPower.logTwoHigh 13195576626765617688

MojoGrimoire.Core.FloatPower.logTwoLow 8786871573303845854

MojoGrimoire.Core.FloatPower.reduceLog 16816496807711804046

MojoGrimoire.Core.ScalarFloat.significand 992828832297570380

MojoGrimoire.Core.ScalarFloat.scale 1115533253403131680

MojoGrimoire.Core.FloatPower.logSingle 16726848511283191337

MojoGrimoire.Core.FloatPower.logDouble 9976451866497884519

MojoGrimoire.Core.FloatPower.logWide 7527822211812093115

MojoGrimoire.Core.ScalarFloat.special? 11753297919773330496
```
