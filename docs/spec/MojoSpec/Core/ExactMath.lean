import VersoManual
import MojoGrimoire.Core.ExactMath
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Exact results: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.ExactMath.one? MojoGrimoire.Core.ExactMath.ofFinite? MojoGrimoire.Core.ScalarFloat.exact?
*Definition: exact results.* The last digits of a tangent, a root or a logarithm to
another base are open. A result has a meaning where the true value is a number of the
type, or the angle of an axis:

- `exp2` of a whole number from $`-1022` to 1022, and in `Float32` from $`-126` to 126;
- `log2` of a power of 2, and `log10` of a power of 10 from 1 on;
- `cbrt` of the cube of a number whose numerator and denominator are below $`2^{18}`;
- `atan`, `asin` and `acos` of 1 and $`-1`: a number of quarters of $`\pi`, rounded once;
- `acosh(1)`, which is 0, and `atanh(1)`, `atanh(-1)` and `log1p(-1)`, which are infinite.

A number that the function does not take, such as `log2(-1)`, gives a NaN, and so does a NaN, but
for `tanh`, `exp2` and, in `Float32`, `acos`, whose result has no meaning here.
In `Float16` the function is that of `Float32`, and its result is rounded again.
:::

:::readable MojoGrimoire.Core.ExactMath.ofZero? MojoGrimoire.Core.ExactMath.ofInfinity?
*Definition: exact results of zeros and infinities.* `exp2` and `cosh` of a zero are 1,
the two logarithms to a base are $`-\infty`, `acos` is $`\pi/2` and `acosh` a NaN. The other
functions give the zero itself, with its sign.

Of an infinity the result is the limit of the function, or a NaN where it has none. In
`Float32` the results of `acos` and `exp2` for an infinity have no meaning here.
:::

:::readable MojoGrimoire.Core.ExactMath.two? MojoGrimoire.Core.ExactMath.hypot? MojoGrimoire.Core.ExactMath.atan2? MojoGrimoire.Core.ScalarFloat.exactPair?
*Definition: `hypot` and `atan2`.* `hypot(x, y)` is $`\sqrt{x^2 + y^2}`, known where
that is a fraction of two numbers below $`2^{18}` or a side is 0. It is infinite when a side
is, also beside a NaN.

`atan2(y, x)` is the angle of the point $`(x, y)`, from $`-\pi` to $`\pi`, known on
the axes and halfway between two. The sign of a zero counts: `atan2(0.0, -1.0)` is $`\pi`
and `atan2(-0.0, -1.0)` is $`-\pi`.
:::

:::readable MojoGrimoire.Core.ExactMath.eighths MojoGrimoire.Core.ExactMath.wholeRoot? MojoGrimoire.Core.ExactMath.root? MojoGrimoire.Core.ExactMath.twoLog? MojoGrimoire.Core.ExactMath.tenLog?
*Definition: roots and whole logarithms.* `eighths k` is $`k \pi / 4`, close enough
for any type. The others find the number whose power is the given one, bit by bit from the
highest, or the whole exponent, if there is one.
:::

```pins
MojoGrimoire.Core.ExactMath.one? 12229794063556976952

MojoGrimoire.Core.ExactMath.ofFinite? 9054966810781176986

MojoGrimoire.Core.ScalarFloat.exact? 469846739578476896

MojoGrimoire.Core.ExactMath.ofZero? 13204819138853423213

MojoGrimoire.Core.ExactMath.ofInfinity? 3429853341063980160

MojoGrimoire.Core.ExactMath.two? 11573712433905178691

MojoGrimoire.Core.ExactMath.hypot? 7225458792183379205

MojoGrimoire.Core.ExactMath.atan2? 1598501085783492639

MojoGrimoire.Core.ScalarFloat.exactPair? 5225055140874446518

MojoGrimoire.Core.ExactMath.eighths 875580450767835750

MojoGrimoire.Core.ExactMath.wholeRoot? 6036435727920758438

MojoGrimoire.Core.ExactMath.root? 12162283276233278302

MojoGrimoire.Core.ExactMath.twoLog? 12619164948030910082

MojoGrimoire.Core.ExactMath.tenLog? 8454581907246689470
```
