import VersoManual
import MojoGrimoire.Core.ParameterText
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Numbers in the name of a struct" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.numberParameter
*Rule: a number as a parameter.* The name of a struct with parameters says each
number followed by its type: `3 : SIMD[DType.int, 1]`.
:::

:::readable MojoGrimoire.Core.ScalarFloat.parameterText MojoGrimoire.Core.FloatFormat.parameterDigits MojoGrimoire.Core.significantDigits MojoGrimoire.Core.significantDigits.dropZeros MojoGrimoire.Core.paddedDecimal
*Rule: a floating-point number as a parameter.* It is rounded to 17 significant
digits for `Float64`, 9 for `Float32`, 5 for `Float16` and 4 for `BFloat16`,
and the zeros at the end are left out. It has an exponent when more than three
zeros would have to fill up the places: `1000` and `0.001`, but `1.0E+4` and
`1.0E-4`. Zero is `0` or `-0`, and an infinity `+Inf` or `-Inf`.
:::

```pins

```
