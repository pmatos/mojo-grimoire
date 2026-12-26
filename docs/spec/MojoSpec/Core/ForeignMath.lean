import VersoManual
import MojoGrimoire.Core.ForeignMath
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Exact functions of C on numbers: readable blocks" =>

:::moduleDocs
:::

C has many functions on floating-point numbers. The ones here have one exact
result. Others, such as `sin` and `exp`, are only close to theirs, so they are
outside the subset.

:::readable MojoGrimoire.Core.FloatNumber.nearestAway MojoGrimoire.Core.FloatNumber.magnitude MojoGrimoire.Core.foreignFloatFunctions
*Definition: functions of one number.* `floor`, `ceil` and `trunc` give the whole
number below, above and towards 0. `round` gives the nearest one, and the one
further from 0 from the middle. `rint` and `nearbyint` give the even one from the
middle. `fabs` gives the magnitude and `sqrt` the root, rounded once. A result of
0 has the sign of the argument.
:::

:::readable MojoGrimoire.Core.FloatNumber.truncatedRemainder MojoGrimoire.Core.FloatNumber.larger MojoGrimoire.Core.FloatNumber.excess MojoGrimoire.Core.foreignFloatPairs
*Definition: functions of two numbers.* `fmod` gives what is left after a
quotient that is rounded towards 0, with the sign of the first number.
`remainder` does the same for the nearest quotient. `fmax` and `fmin` give the
other argument when one is no number. `fdim` gives how far the first is above
the second, or 0. `copysign` gives the first with the sign of the second.
:::

:::readable MojoGrimoire.Core.ScalarFloat.timesPower
*Definition: powers of two.* `ldexp` and `scalbn` multiply by a power of two, and
the result is rounded once.
:::

:::readable MojoGrimoire.Core.FloatNumber.rational? MojoGrimoire.Core.nearestSurely MojoGrimoire.Core.domainError MojoGrimoire.Core.FloatNumber.specialPower? MojoGrimoire.Core.ScalarFloat.foreignPower? MojoGrimoire.Core.ScalarFloat.foreignHypotenuse?
*Definition: powers and roots of sums.* The last digit of `pow` and of `hypot` is the choice of the C library,
which only promises to be close. Where the exact result is not near the middle
between two numbers, every such library gives the nearest one, and so does the
model. Any other power is outside the subset, and so is one whose exponent is
neither a whole number nor half of one.

A power with an infinity, with 0 or with no number has one exact result. `pow(x, 0)`
and `pow(1, y)` are 1 even when the other argument is no number. The power of a
negative number to half of a number is no number, and the function notes the error 33. A result that
is too large or too small is infinite or 0, and it notes the error 34, as it does for a
negative power of 0.

`hypot(x, y)` is the root of $`x^2 + y^2`. It is infinite when one of the two is, even
when the other is no number.
:::

```pins
MojoGrimoire.Core.FloatNumber.nearestAway 2483437258393428027

MojoGrimoire.Core.FloatNumber.magnitude 7786221036667770625

MojoGrimoire.Core.foreignFloatFunctions 3339030281936603038

MojoGrimoire.Core.FloatNumber.truncatedRemainder 7054376246973137699

MojoGrimoire.Core.FloatNumber.larger 4848439393836034545

MojoGrimoire.Core.FloatNumber.excess 180781894319242260

MojoGrimoire.Core.foreignFloatPairs 7212727750624467921

MojoGrimoire.Core.ScalarFloat.timesPower 4892953948418596260

MojoGrimoire.Core.FloatNumber.rational? 9255400619547715567

MojoGrimoire.Core.ScalarFloat.foreignPower? 7145996397040319394

MojoGrimoire.Core.nearestSurely 7446473856023833512

MojoGrimoire.Core.domainError 11942006708191605057

MojoGrimoire.Core.FloatNumber.specialPower? 14301761625614355741

MojoGrimoire.Core.ScalarFloat.foreignHypotenuse? 13815234539727539297
```
