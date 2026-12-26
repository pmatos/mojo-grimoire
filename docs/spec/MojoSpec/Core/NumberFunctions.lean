import VersoManual
import MojoGrimoire.Core.NumberFunctions
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Functions of numbers" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.FloatNumber.nearest MojoGrimoire.Core.FloatNumber.ceil MojoGrimoire.Core.floatFunctions
*Definition: whole numbers near a value.* $`\mathit{nearest}(x)` is the whole
number nearest to $`x`, and the even one of two that are equally near.
$`\mathit{trunc}(x)` is the one between $`x` and zero that is nearest to
$`x`, $`\mathit{floor}(x)` the greatest one that is not more than $`x`, and
$`\mathit{ceil}(x)` the least one that is not less. All leave a NaN and the
infinities as they are, and a result of zero has the sign of $`x`.
:::

:::readable MojoGrimoire.Core.FloatNumber.sqrt
*Definition: the square root.* The result, once rounded to the type of
$`x`, is the number of that type that is nearest to $`\sqrt{x}`. A negative
number and a NaN give a NaN, and a zero gives itself.
:::

:::readable MojoGrimoire.Core.FloatNumber.parts
*Definition: the fraction and the exponent of a number.* For a finite
$`x \ne 0` they are the $`m` and $`e` with $`x = m \cdot 2^e` and
$`1/2 \le |m| < 1`. Zero gives $`(0, 0)`, and any other value itself and 0.
:::

:::readable MojoGrimoire.Core.FloatNumber.copySign MojoGrimoire.Core.FloatNumber.nearestRemainder MojoGrimoire.Core.floatPairFunctions
*Definition: functions of two numbers.* $`\mathit{copysign}(x, y)` is $`x`
with the sign of $`y`. $`\mathit{remainder}(x, y)` is
$`x - y \cdot \mathit{nearest}(x / y)`, exactly, and a zero with the sign
of $`x` when nothing is left. It is $`x` when only $`y` is infinite, and a NaN
when $`x` is infinite, $`y` is 0 or one of them is a NaN.
:::

:::readable MojoGrimoire.Core.ScalarFloat.next
*Definition: the next number.* $`\mathit{nextafter}(x, y)` is the number of the
type of $`x` that comes after $`x` on the way to $`y`. It is $`y` when the two are
equal, the least number with the sign of $`y` when $`x` is zero, the greatest finite
one after an infinity, and a NaN when one of them is a NaN.
:::

:::readable MojoGrimoire.Core.ScalarFloat.scaleBy
*Definition: a number times a power of two.* The result is
$`x \cdot 2^e`, rounded. The power is itself a number of the type of
$`x`: the one with $`e` in the bits of its exponent. An $`e` outside the
exponents of the type wraps in these bits.
:::

:::readable MojoGrimoire.Core.ScalarInt.root
*Definition: the root of an integer.* It is $`\lfloor \sqrt{x} \rfloor`, where
$`x` is read as an `Int`, and 0 when that is negative.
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

MojoGrimoire.Core.FloatNumber.ceil 16938719937997889549

MojoGrimoire.Core.floatFunctions 11546711961165665072

MojoGrimoire.Core.FloatNumber.sqrt 17241747657735055169

MojoGrimoire.Core.FloatNumber.parts 2131501174907736403

MojoGrimoire.Core.FloatNumber.copySign 14040148542429438711

MojoGrimoire.Core.FloatNumber.nearestRemainder 14903228041621965711

MojoGrimoire.Core.floatPairFunctions 15821702118386916100

MojoGrimoire.Core.ScalarFloat.scaleBy 14708810348547048040

MojoGrimoire.Core.ScalarInt.root 10124330733687178247

MojoGrimoire.Core.magnitudeDigits 16439460885357606045

MojoGrimoire.Core.ScalarInt.powMod? 2505616781868140001

MojoGrimoire.Core.ScalarInt.powMod?.inverse 9250773041937817393

MojoGrimoire.Core.ScalarInt.powMod?.bezout 10567240575705267169

MojoGrimoire.Core.ScalarFloat.next 17195565241544208248
```
