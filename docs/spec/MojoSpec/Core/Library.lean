import VersoManual
import MojoGrimoire.Core.Library
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Types that Mojo itself describes" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.appliedName MojoGrimoire.Core.genericOf? MojoGrimoire.Core.libraryGenerics MojoGrimoire.Core.isLibraryName MojoGrimoire.Core.hasherName
*Definition: the types of hashers.* Two kinds of types serve only the hash
of a value, and no program can write their names. The type of the hashers
that a `__hash__` takes is one. The other, for a type $`T`, holds the two
functions that hash a $`T`. The name of each is a text with brackets, as
for a type of tuples.
:::

```pins

MojoGrimoire.Core.appliedName 11131257750672118347

MojoGrimoire.Core.genericOf? 17768018540401446580

MojoGrimoire.Core.libraryGenerics 13846801828712649778

MojoGrimoire.Core.isLibraryName 6190556955548152750

MojoGrimoire.Core.hasherName 4948858142422557284
```
