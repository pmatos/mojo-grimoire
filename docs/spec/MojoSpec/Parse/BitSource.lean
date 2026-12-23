import VersoManual
import MojoGrimoire.Parse.BitSource
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The functions of std.bit" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.nextPowerSource
*Rule: `next_power_of_two(x)`.* The least power of two that is not below $`x`,
and 1 for $`x \le 1`. When the type does not hold that power the result is
undefined, and this semantics gives the program no meaning.
:::

:::readable MojoGrimoire.Parse.bitSource MojoGrimoire.Parse.bitNames
*Definition: the declarations of `std.bit`.* Each function takes one integer of
any type and gives a number of the same type. `rotate_bits_left[k](x)` and
`rotate_bits_right[k](x)` turn the bits of $`x` by $`k` places.
:::

```pins

MojoGrimoire.Parse.nextPowerSource 10436159158384345137

MojoGrimoire.Parse.bitSource 1540920545078290112

MojoGrimoire.Parse.bitNames 1676662130110847994
```
