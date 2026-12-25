import VersoManual
import MojoGrimoire.Parse.LayoutArguments
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The size of memory" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.layoutCall MojoGrimoire.Parse.layoutLength?
*Definition: how many places.* `Layout[T](length=n)` and `Layout[T](count=n)` ask for
$`n` places. Other arguments give `noMatchingInit`. Where the type is known, as in
`alloc[T]({length = n})`, the braces name the argument alone. Braces with other names mean
something only where the type is one that they can make (`bracesValue`).
:::

```pins
MojoGrimoire.Parse.layoutCall 2801010559067027617

MojoGrimoire.Parse.layoutLength? 17487242163089743046
```
