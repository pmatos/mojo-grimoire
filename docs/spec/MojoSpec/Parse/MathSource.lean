import VersoManual
import MojoGrimoire.Parse.MathSource
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The functions of std.math" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.exactSource MojoGrimoire.Parse.wholeSource MojoGrimoire.Parse.exactNames
*Rule: `sqrt`, `floor`, `ceil` and `trunc`.* The result has the type of the
argument. For a floating-point number it is the exact result rounded once.
`floor`, `ceil` and `trunc` leave an integer as it is, and `sqrt` of an
integer is its whole root, rounded down. All four leave a boolean scalar as it is.
:::

:::readable MojoGrimoire.Parse.sineSource
*Rule: `exp`, `log`, `sin` and `cos`.* They take a floating-point number and give
one of its type. The section on exponentials and sines says which digits the
result has. A sine or a cosine whose last digit is not known ends the run outside
the subset.
:::

:::readable MojoGrimoire.Parse.knownSource
*Rule: functions with some known results.* The other functions of floating-point numbers,
such as `tan`, `cbrt` and `hypot`, have the results that the section on exact results
gives. A call with any other result ends the run outside the subset.
:::

:::readable MojoGrimoire.Parse.exactPairSource MojoGrimoire.Parse.copySignSource
*Rule: `copysign`, `remainder` and `nextafter`.* `copysign(x, y)` is $`x` with the sign
of $`y`. Among integers, 0 has no sign of its own and counts as positive.
`remainder(x, y)` takes floating-point numbers alone. It is what is left
of $`x` after the whole multiple of $`y` that is nearest to it.
`nextafter(x, y)` is the number that comes after $`x` on the way to $`y`.
:::

:::readable MojoGrimoire.Parse.fmaSource
*Rule: `fma(a, b, c)`.* It is $`a \cdot b + c`, rounded once. Among
integers it is `a * b + c`.
:::

:::readable MojoGrimoire.Parse.clampSource
*Rule: `clamp(v, lo, hi)`.* It is `max(min(v, hi), lo)`. So the lower bound
wins when the bounds are the wrong way round, and a NaN becomes the upper
bound.
:::

:::readable MojoGrimoire.Parse.ceildivSource MojoGrimoire.Parse.alignSource
*Rule: quotients rounded up.*

- `ceildiv(x, y)` is the quotient of two integers rounded up, or 0 when
  $`y` is 0. Of two floating-point numbers it is `ceil(x / y)`.
- `align_up(x, y)` and `align_down(x, y)` take integers alone. They are the
  multiple of $`y` at the quotient rounded up or down, and 0 when $`y` is 0.
:::

:::readable MojoGrimoire.Parse.iscloseSource MojoGrimoire.Parse.kindSource
*Rule: tests of floating-point numbers.* `isclose(x, y)` holds when `x == y`,
or when both are finite and

$$`|x - y| \le \max(\mathtt{atol}, \mathtt{rtol} \cdot \max(|x|, |y|)).`

Two NaNs are close when `equal_nan` holds, and a NaN is close to nothing else.

`isnan(x)` holds for a NaN, `isinf(x)` for the infinities, and `isfinite(x)`
for every other number. A boolean scalar is finite.
:::

:::readable MojoGrimoire.Parse.modfSource MojoGrimoire.Parse.frexpSource MojoGrimoire.Parse.ldexpSource
*Rule: the parts of a number.*

- `modf(x)` is the pair of `trunc(x)` and the rest, which has the sign of
  $`x`.
- `frexp(x)` is a pair $`(m, e)` with $`x = m \cdot 2^e` and
  $`1/2 \le |m| < 1`. Both parts have the type of $`x`. For zero, a NaN and
  the infinities $`e` is 0.
- `ldexp(x, n)` is $`x \cdot 2^n`, where $`n` is an `Int32`.
:::

:::readable MojoGrimoire.Parse.gcdSteps MojoGrimoire.Parse.lcmSteps MojoGrimoire.Parse.divisorSource MojoGrimoire.Parse.divisorListSource
*Rule: `gcd` and `lcm`.* They take any number of arguments of the type `Int`,
or a list, an array or a view of them, and combine them from the left. The results are not
negative, except that `gcd` of one argument is that argument. Of nothing,
`gcd` is 0 and `lcm` is 1.
:::

:::readable MojoGrimoire.Parse.factorialSource MojoGrimoire.Parse.permSource MojoGrimoire.Parse.combSource
*Rule: `factorial`, `perm` and `comb`.* `factorial(n)` is $`n!`, `perm(n, k)`
counts the choices of $`k` things among $`n` in order, and `comb(n, k)` those
without an order. `perm(n)` is $`n!`, and so is `perm(n, k)` for a negative
$`k`. Both `perm` and `comb` are 0 for $`k > n`. The language does not say what
`factorial` gives for an argument below 0 or above 20, `perm` for a negative
$`n`, or `comb` where the result does not fit an `Int`. Here such a call ends
the program.
:::

:::readable MojoGrimoire.Parse.mathSource
*Definition: the declarations of `std.math`.* The types of the arguments
choose the text, as for a function of the prelude.
:::

```pins
MojoGrimoire.Parse.knownSource 4725586198775981317

MojoGrimoire.Parse.sineSource 15753613726425776084

MojoGrimoire.Parse.exactSource 11919318988641829305

MojoGrimoire.Parse.wholeSource 6473510417893839380

MojoGrimoire.Parse.exactNames 17687489643854666548

MojoGrimoire.Parse.exactPairSource 13724820495075737164

MojoGrimoire.Parse.copySignSource 384798490990325987

MojoGrimoire.Parse.fmaSource 4142324095812068430

MojoGrimoire.Parse.clampSource 912659298858751353

MojoGrimoire.Parse.ceildivSource 15235381440375465852

MojoGrimoire.Parse.alignSource 5901374346689564294

MojoGrimoire.Parse.iscloseSource 11908272823628005464

MojoGrimoire.Parse.kindSource 14914411105616379216

MojoGrimoire.Parse.modfSource 10617982318735422437

MojoGrimoire.Parse.frexpSource 11016734345538412339

MojoGrimoire.Parse.ldexpSource 8328930391534510074

MojoGrimoire.Parse.gcdSteps 10171592195756902701

MojoGrimoire.Parse.lcmSteps 17685227003908067532

MojoGrimoire.Parse.divisorSource 2749147755323286771

MojoGrimoire.Parse.divisorListSource 16209962185165870460

MojoGrimoire.Parse.factorialSource 13157143131994394099

MojoGrimoire.Parse.permSource 10837827524067671204

MojoGrimoire.Parse.combSource 6399476793527856147

MojoGrimoire.Parse.mathSource 15942271498116351600
```
