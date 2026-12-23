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

:::readable MojoGrimoire.Core.FloatRange.index
*Definition: a subscript.* The subscript `r[i]` rounds the product
$`i s` and then the sum, so it can differ from the element at $`i` in the
last digit: `range(0.1, 90.0, 0.1)[5]` is 0.6, and a loop over the same range
gives 0.6000000000000001.
:::

```pins
MojoGrimoire.Core.FloatRange 11402581802346482848

MojoGrimoire.Core.FloatRange.count? 9798505246749885684

MojoGrimoire.Core.ScalarFloat.round 12273653294728195076

MojoGrimoire.Core.FloatNumber.add 7396613568744252069

MojoGrimoire.Core.FloatNumber.div 9378715322203785574

MojoGrimoire.Core.FloatRange.element 3072847740567748215

MojoGrimoire.Core.ScalarFloat.ofIntLiteral 11539429923564192442

MojoGrimoire.Core.FloatNumber.mul 15371773127588889796

MojoGrimoire.Core.FloatRange.index 11257594788495636286
```
