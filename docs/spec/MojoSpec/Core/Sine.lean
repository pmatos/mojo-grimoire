import VersoManual
import MojoGrimoire.Core.Sine
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Core.Sine`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Exponentials, logarithms and sines: readable blocks" =>

:::moduleDocs
:::

`exp`, `log`, `sin` and `cos` of `std.math` take a floating-point number. Their
true values have endless digits, so which number each gives is part of its
meaning.

:::readable MojoGrimoire.Core.ScalarFloat.exp MojoGrimoire.Core.ScalarFloat.log
*Definition: `exp` and `log`.* They are the two halves of a power with a
fractional exponent (`MojoGrimoire.Core.FloatPower.expLog`), with the same steps
and the same roundings. So some results are one unit of the
last place away from the nearest number. In `Float16` and `BFloat16` the steps are
those of `Float32`, and the result is rounded once more.
:::

:::readable MojoGrimoire.Core.Sine.value? MojoGrimoire.Core.Sine.trueValue MojoGrimoire.Core.ScalarFloat.sine? MojoGrimoire.Core.ScalarFloat.nearSine
*Definition: `sin` and `cos`.* In `Float32` every digit is known for numbers below
120 (`MojoGrimoire.Core.SingleSine`). Otherwise the result is the number nearest to the true value,
where that is known to be the one that a machine gives. $`\sin x` is $`x`
and $`\cos x` is 1 for $`|x| < 2^{-30}`. The sine of `-0.0` is `-0.0`, and that of an
infinity or a NaN is a NaN. In `Float16` and `BFloat16` the result is that in
`Float32`, rounded once more.
:::

:::readable MojoGrimoire.Core.Sine.certain
*Rule: the last digit.* The library of the machine computes sines, and its results
are not always the nearest number. With $`v` the true value in units of the last
place, the result is known when $`v` is further from the middle of two numbers
than 0.03 in `Float64` and 0.07 in `Float32`, for numbers from 120 on. That holds for about 94
of 100 numbers in `Float64` and 86 in `Float32`. For the others the program is outside the
subset.
:::

:::readable MojoGrimoire.Core.Sine.arctanInverse MojoGrimoire.Core.Sine.quarterTurn MojoGrimoire.Core.Sine.series MojoGrimoire.Core.Sine.scaledSine
*Definition: the true value.* All numbers here are whole multiples of $`2^{-p}`.
With $`q = \pi / 2`, take off the whole number $`k` of quarters that leaves
the least rest $`r = x - kq`. Then $`\sin x` is $`\sin r`, $`\cos r`,
$`-\sin r` or $`-\cos r` as $`k` is 0, 1, 2 or 3 modulo 4, and $`\cos x` is the
sine of one more quarter. The series of both are added up to terms below
$`2^{-p}`, and $`p` is 200 more than the binary exponent of $`x`, so that at
least 190 bits are right. $`\pi` comes from
$`\pi / 4 = 4 \arctan(1/5) - \arctan(1/239)`.
:::

:::readable MojoGrimoire.Core.scalarFunctions
*Definition: the functions by name.*
:::

```pins
MojoGrimoire.Core.ScalarFloat.exp 6334605547675474029

MojoGrimoire.Core.ScalarFloat.log 3605042135966034269

MojoGrimoire.Core.Sine.value? 2801833923322615572

MojoGrimoire.Core.ScalarFloat.sine? 11344950024408523413

MojoGrimoire.Core.Sine.certain 14497620589200565342

MojoGrimoire.Core.Sine.arctanInverse 11276253613765373315

MojoGrimoire.Core.Sine.quarterTurn 2034869834430094010

MojoGrimoire.Core.Sine.series 7880453063544431071

MojoGrimoire.Core.Sine.scaledSine 4990285948144640977

MojoGrimoire.Core.scalarFunctions 13022793245490446787

MojoGrimoire.Core.Sine.trueValue 18278367024477797517

MojoGrimoire.Core.ScalarFloat.nearSine 14369310176749512131
```
