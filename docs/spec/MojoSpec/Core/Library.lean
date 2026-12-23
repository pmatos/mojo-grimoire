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

:::readable MojoGrimoire.Core.functionName MojoGrimoire.Core.libraryFunctions MojoGrimoire.Core.libraryHelpers MojoGrimoire.Core.libraryFunction?
*Definition: the functions of the prelude.* `min`, `max`, `abs`, `round`,
`divmod`, `pow`, `swap`, `any`, `all`, `hex`, `bin`, `oct`, `repr` and `sort`
are functions that a text in the language declares, once for each list of
types of their arguments. The name of such a declaration holds these types,
and no program can write it. The text of `sort` calls three functions that
no program can call: one that sorts a part of the list, one that compares
two elements, and one that exchanges them.
:::

:::readable MojoGrimoire.Core.mathFunctions MojoGrimoire.Core.assertFunctions MojoGrimoire.Core.importedFunctions
*Definition: the functions that a program must import.* These functions of
the modules `std.math` and `std.testing` are declared by a text in the
same way. A program has them only when it imports them, and may otherwise
use their names for its own.
:::

```pins

MojoGrimoire.Core.appliedName 11131257750672118347

MojoGrimoire.Core.genericOf? 17768018540401446580

MojoGrimoire.Core.libraryGenerics 13846801828712649778

MojoGrimoire.Core.isLibraryName 6190556955548152750

MojoGrimoire.Core.hasherName 4948858142422557284

MojoGrimoire.Core.functionName 17687071460241504966

MojoGrimoire.Core.libraryFunctions 16066975084622520040

MojoGrimoire.Core.libraryFunction? 2146755518582188391

MojoGrimoire.Core.libraryHelpers 13093619823157364531

MojoGrimoire.Core.mathFunctions 17321361945835393935

MojoGrimoire.Core.assertFunctions 15774776674772501735

MojoGrimoire.Core.importedFunctions 7413138184506106442
```
