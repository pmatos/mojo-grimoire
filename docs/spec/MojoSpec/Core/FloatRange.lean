import VersoManual
import MojoGrimoire.Core.FloatRange
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Floating-point ranges" =>

:::moduleDocs
:::

The call `range(a, b, s)` with floating-point arguments describes the
numbers $`a`, $`a + s`, $`a + 2 s` and so on, short of $`b`. Rounding
decides how many there are and what each one is.

:::readable MojoGrimoire.Core.FloatRange MojoGrimoire.Core.FloatRange.count? (pin := MojoGrimoire.Core.ScalarFloat.round) (pin := MojoGrimoire.Core.FloatNumber.add) (pin := MojoGrimoire.Core.FloatNumber.div)
*Definition: the number of elements.* Subtract the start from the end,
divide by the step, and round up to an integer. The difference and the
quotient each round to the type of the elements. A quotient of zero or
less gives no elements, and neither does a step of zero. For example,
`range(0.1, 1.0, 0.3)` has three elements. Its fourth position holds
0.9999999999999999, which is less than the end, but the quotient is
exactly 3. An infinite quotient or a NaN gives no number of elements.
:::

:::readable MojoGrimoire.Core.FloatRange.element (pin := MojoGrimoire.Core.ScalarFloat.ofIntLiteral) (pin := MojoGrimoire.Core.FloatNumber.mul)
*Definition: an element.* The element at position $`i` is
$`a + i s`, rounded once. The position itself is first rounded to the
type, so in `Float16`, where 2049 is no value, the positions 2048 and 2049
hold the same number. Each element comes from the start, so
errors of rounding do not add up. The last element of
`range(1.0, 0.0, -0.3)` is 0.10000000000000003.
:::

:::readable MojoGrimoire.Core.FloatRange.index?
*Definition: a subscript.* The subscript `r[i]` rounds the product
$`i s` and then the sum in `Float16` and `BFloat16`. In `Float32` and
`Float64` the product rounds only when the bounds are constants. When the
two results differ, the subscript has no value here.
:::

```pins
MojoGrimoire.Core.FloatRange 11402581802346482848

MojoGrimoire.Core.FloatRange.count? 3135077885267773662

MojoGrimoire.Core.ScalarFloat.round 7201791893754255254

MojoGrimoire.Core.FloatNumber.add 4554293446105836296

MojoGrimoire.Core.FloatNumber.div 1625199520908833931

MojoGrimoire.Core.FloatRange.element 1355933606220402694

MojoGrimoire.Core.ScalarFloat.ofIntLiteral 12938653265497734222

MojoGrimoire.Core.FloatNumber.mul 2456655468947488136

MojoGrimoire.Core.FloatRange.index? 6526695990449584939
```
