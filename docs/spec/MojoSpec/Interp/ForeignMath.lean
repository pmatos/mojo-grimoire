import VersoManual
import MojoGrimoire.Interp.ForeignMath
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "C functions on floating-point numbers: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Interp.otherFloatFunctions MojoGrimoire.Interp.floatFunction?
*Definition: the names.* A function on `Float64` and the one on `Float32` have the
same name but for an `f` at the end. A call must pass numbers of the format that
the function takes, since another one would go where the function does not
look. Such a call is outside the subset.
:::

:::readable MojoGrimoire.Interp.binaryExponent MojoGrimoire.Interp.runOnFloats
*Definition: the functions.* Besides the functions with one exact result,

- `frexp` splits a number into a fraction from 1/2 on and below 1, and a power
  of two, whose exponent it stores;
- `modf` splits it into a whole number, which it stores, and the rest;
- `lround`, `llround`, `lrint` and `llrint` round to an integer. A result that is
  no `Int64` is outside the subset;
- `isnan`, `isinf` and `finite` test a number.

The root of a negative number is no number, and `sqrt` notes the error 33. `pow` and
`hypot` note the errors that the section before names.
:::

```pins
MojoGrimoire.Interp.otherFloatFunctions 7993077162504747552

MojoGrimoire.Interp.floatFunction? 12560350088221176001

MojoGrimoire.Interp.binaryExponent 4917397514767568491

MojoGrimoire.Interp.runOnFloats 14506219035036284855
```
