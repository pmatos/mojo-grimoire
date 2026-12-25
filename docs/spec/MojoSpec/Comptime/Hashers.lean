import VersoManual
import MojoGrimoire.Comptime.Hashers
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Hashers of the program for each type of number: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.givenNumbers MojoGrimoire.Comptime.hasherMethods MojoGrimoire.Comptime.withHasherMethods
*Definition: the instances of `_update_with_simd`.* The parameter `value: SIMD[_, _]`
of `_update_with_simd` stands for a number of any type, so the method has an instance for
each type of number that the program may give it. The other two methods of a hasher have
one instance each.
:::

```pins
MojoGrimoire.Comptime.givenNumbers 10042629232480641392

MojoGrimoire.Comptime.hasherMethods 11844729737344865739

MojoGrimoire.Comptime.withHasherMethods 18036183774128480090
```
