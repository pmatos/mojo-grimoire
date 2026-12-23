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
`divmod`, `pow`, `swap`, `any`, `all`, `hex`, `bin`, `oct`, `repr`, `sort`
and `chr` are functions that a text in the language declares, once for each list of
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

:::readable MojoGrimoire.Core.buildFunctions MojoGrimoire.Core.machineFunctions
*Definition: the names of `std.sys`.* A program that imports one of these names
gets a declaration of it. The first list asks about the build of the program.
The second runs instructions of the machine, which are outside this semantics.
:::

```pins

MojoGrimoire.Core.appliedName 17271882989180540959

MojoGrimoire.Core.genericOf? 2268654049951151835

MojoGrimoire.Core.libraryGenerics 12220090738473256599

MojoGrimoire.Core.isLibraryName 522345193732442129

MojoGrimoire.Core.hasherName 5916206096141227314

MojoGrimoire.Core.functionName 293329197587072482

MojoGrimoire.Core.libraryFunctions 4091132089499543250

MojoGrimoire.Core.libraryFunction? 2437136177648650549

MojoGrimoire.Core.libraryHelpers 9312160774152729725

MojoGrimoire.Core.mathFunctions 14738869062811582049

MojoGrimoire.Core.assertFunctions 11500708095502669173

MojoGrimoire.Core.importedFunctions 11404001535482298494

MojoGrimoire.Core.libraryArity 11155486246883507168

MojoGrimoire.Core.buildFunctions 5713101325181437345

MojoGrimoire.Core.machineFunctions 2698753973557923797
```
