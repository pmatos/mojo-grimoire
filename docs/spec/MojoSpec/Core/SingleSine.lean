import VersoManual
import MojoGrimoire.Core.SingleSine
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Sines in single precision: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.SingleSine.value? MojoGrimoire.Core.SingleSine.quarters MojoGrimoire.Core.SingleSine.quarterTurn MojoGrimoire.Core.SingleSine.double
*Definition: `sin` and `cos` in `Float32`.* For $`|x| < 2^{-12}` the sine is $`x` and the
cosine 1. For any other $`|x| < 120` all steps are in `Float64`, each rounded. With $`q`
the number in `Float64` that is nearest to $`\pi / 2` and $`n` the whole number nearest to
$`x / q`, the rest is $`z = x - nq`. The sine is that of $`z`, its cosine, or the
negative of one of them as $`n` is 0, 1, 2 or 3 modulo 4, rounded to `Float32`. The cosine of
$`x` is the sine of one more quarter of a turn.

The product $`nq` may be rounded before it is taken off or not. The result has a meaning
when it is the same both ways, which holds for all but 17 of the numbers from 0 to 120.
:::

:::readable MojoGrimoire.Core.SingleSine.smallSine MojoGrimoire.Core.SingleSine.smallCosine
*Definition: the polynomials.* For $`|z| \le \pi / 4`, with the constants above close to
those of the series of the two functions,
$$`\sin z \approx z - s_1 z^3 + z^5 (s_2 - s_3 z^2) \qquad \cos z \approx 1 - c_1 z^2 + c_2 z^4 + z^6 (c_4 z^2 - c_3)`
:::

```pins
MojoGrimoire.Core.SingleSine.value? 12385781979246680569

MojoGrimoire.Core.SingleSine.quarters 13318252585359120429

MojoGrimoire.Core.SingleSine.quarterTurn 414001651795211335

MojoGrimoire.Core.SingleSine.double 3982336107194378009

MojoGrimoire.Core.SingleSine.smallSine 17685683566237402844

MojoGrimoire.Core.SingleSine.smallCosine 12809116274638852168
```
