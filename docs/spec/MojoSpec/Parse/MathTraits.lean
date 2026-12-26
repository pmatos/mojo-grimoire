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
All but `Roundable` come from `std.math`. `DivModable` alone is also `ImplicitlyCopyable`
and `Movable`: a value of a type parameter with that bound can be copied and moved.
:::

```pins
MojoGrimoire.Parse.mathTraits 741225512756718686

MojoGrimoire.Parse.mathMethods 16011302414763221362

MojoGrimoire.Parse.withMathTraits 13328120492743535442

MojoGrimoire.Parse.askedMath? 5742158280079420704
```
