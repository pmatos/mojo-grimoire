import VersoManual
import MojoGrimoire.Core.Float
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Floating-point values" =>

:::moduleDocs
:::

A floating-point scalar holds one binary number. Its format determines
which values it can hold and how closely spaced they are. The rules
here describe the eight ordinary arithmetic formats. The four-bit
and exponent-only formats have separate rules.

:::readable MojoGrimoire.Core.FloatFormat MojoGrimoire.Core.FloatFormat.name MojoGrimoire.Core.FloatFormat.all MojoGrimoire.Core.FloatFormat.ofName? MojoGrimoire.Core.FloatFormat.ofDType?
The ordinary scalar names are `Float64`, `Float32`, `Float16`, `BFloat16`,
`Float8_e4m3fn`, `Float8_e4m3fnuz`, `Float8_e5m2` and `Float8_e5m2fnuz`.
Each name in lower case gives its `DType` field. For example, `Float16`,
`Scalar[DType.float16]` and `SIMD[DType.float16, 1]` denote the same
type. Only a single lane is a scalar.
:::

:::readable MojoGrimoire.Core.FloatFormat.fractionBits MojoGrimoire.Core.FloatFormat.exponentBits MojoGrimoire.Core.FloatFormat.width MojoGrimoire.Core.FloatFormat.unsignedZero MojoGrimoire.Core.FloatFormat.bias MojoGrimoire.Core.FloatFormat.hasInfinity
Each format has a sign bit, $`k` exponent bits and $`p` fraction bits.
The exponent bias is $`b = 2^{k-1} - 1`, except in the two formats
ending in `fnuz`, which use $`b = 2^{k-1}` and have only one zero.

* `Float64` has $`(k,p)=(11,52)` and `Float32` has $`(8,23)`.
* `Float16` has $`(5,10)`. `BFloat16` has $`(8,7)`, giving it
  the exponent range of `Float32` and fewer significant bits.
* In the eight-bit formats, `e4m3` means $`(4,3)` and `e5m2` means
  $`(5,2)`. The formats ending in `fn` or `fnuz` have no infinities.
:::

:::readable MojoGrimoire.Core.ScalarFloat MojoGrimoire.Core.ScalarFloat.ofBits MojoGrimoire.Core.FloatFormat.signBit MojoGrimoire.Core.ScalarFloat.negative MojoGrimoire.Core.ScalarFloat.magnitude MojoGrimoire.Core.ScalarFloat.exponent MojoGrimoire.Core.FloatFormat.hiddenBit
Read the low $`1+k+p` bits as a sign $`s`, an exponent field $`E`
and a fraction field $`F`, from high to low. The sign bit has weight
$`2^{k+p}`. Removing it leaves the magnitude encoding $`E2^p+F`.
The weight $`2^p` is also that of the leading bit of the significand
of a normal number.
:::

:::readable MojoGrimoire.Core.FloatFormat.topExponent MojoGrimoire.Core.FloatFormat.maxFinite
Let $`T=(2^k-1)2^p` be the encoding with all exponent bits set
and all other bits clear. Formats with infinities have largest finite
magnitude encoding $`T-1`. In `Float8_e4m3fn` it is $`126`. Both
formats with a single zero use all $`127` positive nonzero encodings
for finite numbers.
:::

:::readable MojoGrimoire.Core.FloatNumber MojoGrimoire.Core.ScalarFloat.special? MojoGrimoire.Core.ScalarFloat.value MojoGrimoire.Core.ScalarFloat.significand MojoGrimoire.Core.ScalarFloat.scale
A finite number has an exact rational value. For a normal number
the value is $`(-1)^s (2^p+F)2^{E-b-p}`. With $`E=0` the leading
bit is absent and the value is $`(-1)^s F2^{1-b-p}`. These are the
subnormal numbers when $`F \ne 0`. For example, the least positive
`Float16` is $`2^{-24}`.

The following encodings take precedence over those formulas.

* An all-zero magnitude gives positive or negative zero according to
  the sign. In a format with a single zero, the sign bit alone gives
  NaN instead.
* In a format with infinities, magnitude $`T` gives an infinity with
  the indicated sign. Greater magnitudes give NaN.
* In `Float8_e4m3fn` magnitude $`127` gives NaN with either sign.

Different NaN encodings have the same numerical classification.
:::

:::readable MojoGrimoire.Core.FloatNumber.toBool MojoGrimoire.Core.FloatNumber.truncate?
Both zeros are false. Every other number, including NaN, is true.
Truncation of a finite value discards its fractional part toward zero,
so $`-2.75` gives $`-2`. Neither NaN nor an infinity has an integer
part. Truncation alone does not determine whether an integer conversion
is available or the result fits its destination.
:::

```pins
MojoGrimoire.Core.FloatFormat 15043011624541207463

MojoGrimoire.Core.FloatFormat.name 1241565709958279165

MojoGrimoire.Core.FloatFormat.all 17766528483254834053

MojoGrimoire.Core.FloatFormat.ofName? 12509638310451045992

MojoGrimoire.Core.FloatFormat.ofDType? 11295913410603828716

MojoGrimoire.Core.FloatFormat.fractionBits 9183187607099055443

MojoGrimoire.Core.FloatFormat.exponentBits 673715036136895548

MojoGrimoire.Core.FloatFormat.width 16526526262152846207

MojoGrimoire.Core.FloatFormat.unsignedZero 151131325503398934

MojoGrimoire.Core.FloatFormat.bias 6311080950722096345

MojoGrimoire.Core.FloatFormat.hasInfinity 17730234374824894397

MojoGrimoire.Core.ScalarFloat 1384114821420035083

MojoGrimoire.Core.ScalarFloat.ofBits 10093079368483442144

MojoGrimoire.Core.FloatFormat.signBit 13660210754082338080

MojoGrimoire.Core.ScalarFloat.negative 1787893253562675976

MojoGrimoire.Core.ScalarFloat.magnitude 5531320324087140831

MojoGrimoire.Core.ScalarFloat.exponent 3624236530984625134

MojoGrimoire.Core.FloatFormat.hiddenBit 8629194576192992050

MojoGrimoire.Core.FloatFormat.topExponent 11640685627731018124

MojoGrimoire.Core.FloatFormat.maxFinite 2484597818601327209

MojoGrimoire.Core.FloatNumber 9158070862747762352

MojoGrimoire.Core.ScalarFloat.special? 11753297919773330496

MojoGrimoire.Core.ScalarFloat.value 17497051532536569313

MojoGrimoire.Core.ScalarFloat.significand 992828832297570380

MojoGrimoire.Core.ScalarFloat.scale 1115533253403131680

MojoGrimoire.Core.FloatNumber.toBool 6942179838380181548

MojoGrimoire.Core.FloatNumber.truncate? 797184126097541389
```
