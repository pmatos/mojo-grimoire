import VersoManual
import MojoGrimoire.Parse.NumberHelperSource
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Number helpers: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.iotaSource MojoGrimoire.Parse.laneWiseSource
*Rule: counting up.* `iota[dt, n](x)` is the vector with $`n` lanes whose lane $`i` is $`i + x`, wrapped or rounded in the type
$`dt`. With one lane it is $`x` itself. Without an argument $`x` is 0. `iota(xs, x)` writes these numbers into a list, an array or
a span that can change, and `iota(p, n, x)` to the $`n` places from the pointer $`p` on, for an `Int` $`x`. For example:

```
from std.math import iota

def main():
    print(iota[DType.int32, 4](5))
    var xs = List[Float64](length=3, fill=0)
    iota(xs, 10)
    print(xs)
```

This prints `[5, 6, 7, 8]` and `[10.0, 11.0, 12.0]`. In memory the numbers are written in blocks of
$`w` elements, as many as a vector register holds, `simd_width_of[dt]()`. In a full block that starts at the index $`b`, the element
$`b + j` is the sum of $`j` and $`b + x`, each rounded before. An element after the last full block is $`i + x`, rounded once.
This only tells for floating-point numbers that are too large to be exact. `DType.bool` is `violatedConstraint`.
:::

:::readable MojoGrimoire.Parse.wideProductSource
*Rule: whole products.* `mulwide(a, b)` is the product of two `UInt32` as a `UInt64`, or of two `Int32` as an
`Int64`, so it never wraps. `mulhi(a, b)` is the higher half of the whole product, in the type of
the arguments, which may also be `UInt64` or `Int64`. Two literals fit more than one of these
functions: `mulhi(2, 3)` is `ambiguousCall`.
:::

:::readable MojoGrimoire.Parse.ulpSource MojoGrimoire.Parse.logbSource MojoGrimoire.Parse.scalbSource MojoGrimoire.Parse.recipSource MojoGrimoire.Parse.powerSource MojoGrimoire.Parse.exponentSource
*Rule: the parts of floating-point numbers.* Each of these works on one number or on every lane of a vector:

- `ulp(x)` is the distance from $`|x|` to the next number above it, for `Float32` and `Float64`. For the largest finite number it is
  the distance to the one below, and at 0 the smallest number above 0.
- `logb(x)` is the exponent $`e` with $`2^e \le |x| < 2^{e+1}`, also for a number below the normal ones. At 0 it is negative infinity.
- `scalb(x, n)` is $`x \cdot 2^n`, rounded once. It is a NaN for an $`n` with a fraction, for 0 with an infinite $`n`, and for an
  infinity with a negative infinite one.
- `recip(x)` is $`1 / x`.

The first two give infinity for an infinity, and each gives a NaN for a NaN. For whole numbers they are `violatedConstraint`.
:::

:::readable MojoGrimoire.Parse.polynomialSource
*Rule: polynomials.* `polynomial_evaluate[c](x)` is $`c_0 + c_1 x + \dots + c_{k-1} x^{k-1}` for the list $`c` of $`k`
coefficients, which is known at compile time and has the type of $`x` as that of its elements. The result starts as the last coefficient. For each
coefficient before it, the result becomes itself times $`x` plus that coefficient, rounded once. An empty list is `violatedConstraint`.
:::

:::readable MojoGrimoire.Parse.unsignedSources
*Rule: an `Int` read without its sign.* The functions of `std.math.uutils` take the bits of an `Int` as a number from 0 to
$`2^{64} - 1`, and give the bits of their result as an `Int`. `ufloordiv(a, b)` is the quotient rounded
down, `uceildiv(a, b)` rounded up, and `udivmod(a, b)` and `udivmod_unchecked(a, b)` are the quotient with the rest.
`ualign_down(x, n)` and `ualign_up(x, n)` are the nearest multiples of $`n`. `umod(a, b)` is the rest, for
numbers and vectors of every integer type. A division by 0 has no meaning here.
:::

:::readable MojoGrimoire.Parse.maskSources
*Rule: masks.* `is_negative(x)` has every bit set, which is -1, where a lane of $`x` is below 0, and else no bit. It
takes integers with a sign, and others are `violatedConstraint`. `splat(b)` is the `Int` -1 for `True` and 0 for `False`, and
`splat[dt](m)` gives each lane of the mask $`m` in the type $`dt` the same way: the largest number of a type without a sign, `-1.0` or `True`.
:::

:::readable MojoGrimoire.Parse.fastDivSource
*Rule: a prepared divisor.* `FastDiv[dt](d)` holds what a division by $`d` needs. `x / q` and `x % q` take and give numbers of
the type `FastDiv[dt].uint_type`, which has the $`N` bits of $`dt` and no sign. Let $`l` be $`\log_2 d`, rounded up. For a power of two the
quotient is $`\lfloor x / 2^l \rfloor`. For any other divisor, with $`m = \lfloor 2^N (2^l - d) / d \rfloor + 1` modulo $`2^N`, it is

$$`\left\lfloor \frac{t + \lfloor (x - t) / 2 \rfloor}{2^{l-1}} \right\rfloor \qquad t = \lfloor m x / 2^N \rfloor`

With 32 and 64 bits this is $`\lfloor x / d \rfloor`. With 8 and 16 bits $`t` is 0 instead, so the quotient
is $`\lfloor x / 2^l \rfloor` for every divisor: `254 / FastDiv[DType.uint8](3)` is 63, and not 84. The remainder is $`x` less $`d` times the quotient.

`print(q)` shows the fields on six lines. A type with more than 64 bits is `violatedConstraint`. A divisor below 1, or
one that does not fit in $`N` bits, has no meaning here.
:::

:::readable MojoGrimoire.Parse.numberHelperSources MojoGrimoire.Parse.sharedNumberSources MojoGrimoire.Parse.ownConstants
*Definition: the declarations of the number helpers.* Each name has its declaration. What `ulp`, `logb` and
`scalb` share stands once in a program that names two of them. `log2e` is a constant beside them, the logarithm of $`\mathrm{e}` to
the base 2.
:::

```pins
MojoGrimoire.Parse.iotaSource 11789811238259512108

MojoGrimoire.Parse.laneWiseSource 8234780072934943743

MojoGrimoire.Parse.wideProductSource 13487156235411043418

MojoGrimoire.Parse.ulpSource 515697915171764861

MojoGrimoire.Parse.logbSource 17059903182673031169

MojoGrimoire.Parse.scalbSource 6017723465012841052

MojoGrimoire.Parse.recipSource 16609383813974854520

MojoGrimoire.Parse.powerSource 402425286100169264

MojoGrimoire.Parse.exponentSource 15230121241672946001

MojoGrimoire.Parse.polynomialSource 5748092475110781551

MojoGrimoire.Parse.unsignedSources 2452931170617178955

MojoGrimoire.Parse.maskSources 8771729427321291214

MojoGrimoire.Parse.fastDivSource 2108899324106951535

MojoGrimoire.Parse.numberHelperSources 11794087472080420649

MojoGrimoire.Parse.sharedNumberSources 6471370514309491106

MojoGrimoire.Parse.ownConstants 2642657105657432391
```
