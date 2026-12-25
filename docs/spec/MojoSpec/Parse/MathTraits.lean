import VersoManual
import MojoGrimoire.Parse.MathTraits
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The traits of rounding and division: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.mathTraits MojoGrimoire.Parse.mathMethods MojoGrimoire.Parse.withMathTraits MojoGrimoire.Parse.askedMath?
*Rule: rounding and division of the program's types.* `ceil(a)`, `floor(a)`, `trunc(a)`,
`round(a)`, `round(a, n)`, `ceildiv(a, b)` and `divmod(a, b)` of a value $`a` of a struct
are the calls of `__ceil__`, `__floor__`, `__trunc__`, `__round__`, `__ceildiv__` and
`__divmod__` on it. The struct must declare the trait: `Ceilable`, `Floorable`, `Truncable`,
`Roundable`, `CeilDivable` or `DivModable`. With the method alone the call does not fit.
All but `Roundable` come from `std.math`.
:::

```pins
MojoGrimoire.Parse.mathTraits 0

MojoGrimoire.Parse.mathMethods 0

MojoGrimoire.Parse.withMathTraits 0

MojoGrimoire.Parse.askedMath? 0
```
