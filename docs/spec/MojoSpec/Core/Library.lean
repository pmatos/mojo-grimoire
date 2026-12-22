import VersoManual
import MojoGrimoire.Core.Library
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Types that Mojo itself describes" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.appliedName MojoGrimoire.Core.genericOf? MojoGrimoire.Core.libraryGenerics MojoGrimoire.Core.libraryArity MojoGrimoire.Core.isLibraryName MojoGrimoire.Core.hasherName
*Definition: the types of dictionaries and of hashers.* `Dict[K, V]` is the
type of dictionaries and `DictEntry[K, V]` that of their pairs, each with
two arguments (`libraryArity`). Two more kinds of types serve only the hash
of a value, and no program can write their names. The type of the hashers
that a `__hash__` takes is one. The other, for a type $`T`, holds the two
functions that hash a $`T`. The name of each of these types is a text with
brackets, as for a type of tuples.
:::

:::readable MojoGrimoire.Core.functionName MojoGrimoire.Core.libraryFunctions MojoGrimoire.Core.libraryHelpers MojoGrimoire.Core.libraryFunction?
*Definition: the functions of the prelude.* `min`, `max`, `abs`, `round`,
`divmod`, `pow`, `swap`, `any`, `all`, `hex`, `bin`, `oct`, `repr` and `sort`
are functions that a text in the language declares, once for each list of
types of their arguments. The name of such a declaration holds these types,
and no program can write it. The text of `sort` calls three functions that
no program can call: one that sorts a part of the list, one that compares
two elements, and one that exchanges them.
:::

```pins

MojoGrimoire.Core.appliedName 11131257750672118347

MojoGrimoire.Core.genericOf? 17768018540401446580

MojoGrimoire.Core.libraryGenerics 14956113076159579513

MojoGrimoire.Core.isLibraryName 13325245890570764502

MojoGrimoire.Core.hasherName 4948858142422557284

MojoGrimoire.Core.functionName 17687071460241504966

MojoGrimoire.Core.libraryFunctions 16066975084622520040

MojoGrimoire.Core.libraryFunction? 7864966323429331930

MojoGrimoire.Core.libraryHelpers 13093619823157364531

MojoGrimoire.Core.libraryArity 4755354099750692536
```
