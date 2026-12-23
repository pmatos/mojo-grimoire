import VersoManual
import MojoGrimoire.Parse.DictTypes
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Declaring the types of dictionaries" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.keyTy
*Rule: the types of keys.* A key has a hash and can be compared for
equality.
:::

:::readable MojoGrimoire.Parse.entryDecl MojoGrimoire.Parse.dictParts MojoGrimoire.Parse.joined MojoGrimoire.Parse.dictDecl
*Definition: the declaration of `Dict[K, V]`.* It has the members of the
section above, and those that copy, compare or write the pairs only when
its keys and values can be copied, compared or written. It has `clear` only when
both are `Deinitable`. It is never copied
implicitly. The types of its pairs and of what its methods give are declared
with it.
:::

```pins

MojoGrimoire.Parse.keyTy 14265593682279689883

MojoGrimoire.Parse.entryDecl 5758330562785470242

MojoGrimoire.Parse.dictParts 5423014761084662511

MojoGrimoire.Parse.joined 6447950157798401021

MojoGrimoire.Parse.dictDecl 1920120335440101926
```
