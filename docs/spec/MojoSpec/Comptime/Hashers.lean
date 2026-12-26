import VersoManual
import MojoGrimoire.Comptime.Hashers
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Hashers of the program for each type of number: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.declaredText MojoGrimoire.Comptime.givenNumbers MojoGrimoire.Comptime.givenVectors MojoGrimoire.Comptime.hasherMethods MojoGrimoire.Comptime.withHasherMethods
*Definition: the instances of `_update_with_simd`.* The parameter `value: SIMD[_, _]`
of `_update_with_simd` stands for a number of any type, so the method has an instance for
each type of number that the program may give it. It also has one for each vector of these
types whose number of lanes the program writes last in some brackets, as in
`SIMD[DType.int8, 4]` and `v.slice[2]()`. The other two methods of a hasher have
one instance each.
:::

```pins
MojoGrimoire.Comptime.givenNumbers 12918939410979280961

MojoGrimoire.Comptime.hasherMethods 17911506548958365218

MojoGrimoire.Comptime.withHasherMethods 6285895060152836374

MojoGrimoire.Comptime.declaredText 6094517735518287146

MojoGrimoire.Comptime.givenVectors 17330759614712032621
```
