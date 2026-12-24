import VersoManual
import MojoGrimoire.Parse.DictTypes
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Declaring the types of dictionaries and sets" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.keyTy
*Rule: the types of keys.* A key of a dictionary or an element of a set has a hash and can be compared for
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

:::readable MojoGrimoire.Parse.setDecl MojoGrimoire.Parse.setLiteralDecl
*Definition: the declaration of `Set[T]`.* It has the members that the
section above gives to every set, but `add` and `clear` only when its elements
are `Deinitable`, and those that take another set only when they can be
copied too. Such a set can be copied, compared and hashed,
and one whose elements can be written is written. It is never copied
implicitly. A set literal of $`n` elements calls a function that takes them.
:::

:::readable MojoGrimoire.Parse.containsDecl
*Definition: a search.* `x in xs` on a list, an array or a tuple calls a
function that compares $`x` with the elements. Of a tuple, those of the type
of $`x` count.
:::

```pins

MojoGrimoire.Parse.keyTy 14265593682279689883

MojoGrimoire.Parse.entryDecl 5758330562785470242

MojoGrimoire.Parse.dictParts 5423014761084662511

MojoGrimoire.Parse.joined 6447950157798401021

MojoGrimoire.Parse.dictDecl 1920120335440101926

MojoGrimoire.Parse.setDecl 10931477188540772782

MojoGrimoire.Parse.setLiteralDecl 10361706525462959135

MojoGrimoire.Parse.containsDecl 12066350041695859838
```
