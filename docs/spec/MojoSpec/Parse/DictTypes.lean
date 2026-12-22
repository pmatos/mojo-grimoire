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
its keys and values can be copied, compared or written. It is never copied
implicitly. The types of its pairs and of what its methods give are declared
with it.
:::

```pins

MojoGrimoire.Parse.keyTy 15949980859749871292

MojoGrimoire.Parse.entryDecl 4079699854089181148

MojoGrimoire.Parse.dictParts 1474783911282895920

MojoGrimoire.Parse.joined 5015978620900082709

MojoGrimoire.Parse.dictDecl 2592165607346784509
```
