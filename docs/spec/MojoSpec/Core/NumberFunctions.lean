import VersoManual
import MojoGrimoire.Core.NumberFunctions
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Functions of numbers" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.FloatNumber.nearest MojoGrimoire.Core.wholeFunctions
*Definition: whole numbers near a value.* $`\mathit{nearest}(x)` is the whole
number nearest to $`x`, and the even one of two that are equally near.
$`\mathit{trunc}(x)` is the one between $`x` and zero that is nearest to
$`x`. Both leave a NaN and the infinities as they are, and a result of zero
has the sign of $`x`.
:::

:::readable MojoGrimoire.Core.magnitudeDigits
*Definition: the digits of an integer.* They are those of $`|x|` in a base
of at most 16, with the letters `a` to `f` after `9`, and `0` for zero.
:::

:::readable MojoGrimoire.Core.ScalarInt.powMod? MojoGrimoire.Core.ScalarInt.powMod?.inverse MojoGrimoire.Core.ScalarInt.powMod?.bezout
*Definition: a power by a modulus.* Let $`m \ne 0`. The result is the number
with the sign of $`m`, or zero, and a magnitude less than $`|m|`, that is
congruent modulo $`m` to

- $`b^e` for $`e \ge 0`,
- $`c^{-e}` for $`e < 0`, where $`b \cdot c \equiv 1 \pmod m`.

There is no result for $`m = 0`, and none for a negative exponent when
$`b` and $`m` share a divisor greater than 1. Nothing overflows on the way.
:::

```pins

MojoGrimoire.Core.FloatNumber.nearest 8869569504073829116

MojoGrimoire.Core.wholeFunctions 9249363253327203833

MojoGrimoire.Core.magnitudeDigits 16439460885357606045

MojoGrimoire.Core.ScalarInt.powMod? 2505616781868140001

MojoGrimoire.Core.ScalarInt.powMod?.inverse 9250773041937817393

MojoGrimoire.Core.ScalarInt.powMod?.bezout 10567240575705267169
```
