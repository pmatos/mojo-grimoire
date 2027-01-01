import VersoManual
import MojoGrimoire.Parse.ComplexSource
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Complex numbers: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.complexSource MojoGrimoire.Parse.complexShortNames
*Rule: the type `ComplexSIMD`.* The package `std.complex` has the struct `ComplexSIMD[t, n]`:
$`n` complex numbers with parts of the type $`t`, any type of a number. Its two fields, `re`
and `im`, are vectors `SIMD[t, n]`. `ComplexScalar[t]` is the type with one lane, and
`ComplexFloat32` and `ComplexFloat64` are two of these:

```
from std.complex import ComplexFloat64

def main():
    var x = ComplexFloat64(3, 4)
    print(x * x, x.conj(), x.squared_norm())
```

This prints `-7.0 + 24.0i 3.0 + -4.0i 25.0`.

`ComplexSIMD(a, b)` takes the two parts, and the second is 0 when it is left out.
`from_interleaved=` takes both parts from one vector of twice the length, a real part and
an imaginary part in turn, and `from_deinterleaved=` takes first all real parts and then
all imaginary ones. Nothing converts to a complex number implicitly.

Below, $`x = a + bi` and $`y = c + di`, `fma(p, q, r)` is $`p q + r` rounded once, and
every other step is rounded by itself.

* `x + y` and `x - y` add and subtract the parts, `-x` changes the sign of both, and
  `x.conj()` that of the second.
* `x * y` is `fma(a, c, -(b * d))` and `fma(a, d, b * c)`. With one number $`s` of the type
  $`t`, `x * s` and `s * x` multiply both parts by it.
* `x / y` is `fma(a, c, b * d) / m` and `fma(b, c, -(a * d)) / m`, for `m = y.squared_norm()`.
* `x.squared_norm()` is `fma(a, a, b * b)`, and `x.norm()` is its square root.
* `x.fma(y, z)` is $`x y + z` with both parts as two nested `fma`, so its last digit can differ
  from that of `x * y + z`. `x.squared_add(z)` is $`x^2 + z`.

Of the augmented operators there is only `*=`. `x == y` is one `Bool`, which holds when every
lane of both parts is equal. The square root of an integer has no meaning here, so `norm()` of
a number with integer parts is a `violatedConstraint` where it is called.

A number prints as its real part and, if the imaginary part is not 0, ` + `, that part and `i`:
`3.0 + -4.0i`. Several lanes stand in brackets. `repr` puts this in parentheses after the type,
with the name of the `DType` alone and the number of lanes: `ComplexSIMD[float64, 1](3.0 + -4.0i)`.
:::

:::readable MojoGrimoire.Parse.complexAbsSource
*Rule: `abs` of a complex number.* `std.complex` has a function `abs` of its own, which gives
`x.norm()`. A file that imports it has no `abs` of numbers. The `abs` of the prelude takes no
complex number.
:::

```pins
MojoGrimoire.Parse.complexSource 14001427258500390697

MojoGrimoire.Parse.complexShortNames 13252457594131147318

MojoGrimoire.Parse.complexAbsSource 11628255587094031459
```
