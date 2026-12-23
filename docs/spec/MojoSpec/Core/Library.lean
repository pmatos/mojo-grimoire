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

:::readable MojoGrimoire.Core.neverName
*Definition: the name of `Never`.* `Never` is the type of a call that does not
return. It has such a name too, so that a struct of the program that is called
`Never` is another type.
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

:::readable MojoGrimoire.Core.mathFunctions MojoGrimoire.Core.assertFunctions MojoGrimoire.Core.bitFunctions MojoGrimoire.Core.turnFunctions MojoGrimoire.Core.exitFunctions MojoGrimoire.Core.environmentFunctions MojoGrimoire.Core.clockFunctions MojoGrimoire.Core.importedFunctions
*Definition: the functions that a program must import.* These functions of
the modules `std.math`, `std.testing`, `std.bit` and `std.sys` are declared by a
text in the same way. Those of `std.os` on the environment and those of
`std.time` on the clock are operations on what surrounds the run. A program has
all of these only when it imports them, and may otherwise use their names for
its own.
:::

```pins

MojoGrimoire.Core.appliedName 17271882989180540959

MojoGrimoire.Core.genericOf? 2268654049951151835

MojoGrimoire.Core.libraryGenerics 3007539800995079321

MojoGrimoire.Core.isLibraryName 17679189814814867206

MojoGrimoire.Core.hasherName 5916206096141227314

MojoGrimoire.Core.functionName 293329197587072482

MojoGrimoire.Core.libraryFunctions 2162786217507334886

MojoGrimoire.Core.libraryFunction? 2437136177648650549

MojoGrimoire.Core.libraryHelpers 9312160774152729725

MojoGrimoire.Core.mathFunctions 14738869062811582049

MojoGrimoire.Core.assertFunctions 11500708095502669173

MojoGrimoire.Core.importedFunctions 4443884078367016369

MojoGrimoire.Core.bitFunctions 17851657688214610024

MojoGrimoire.Core.turnFunctions 13411443623894114098

MojoGrimoire.Core.neverName 7922401424129063922

MojoGrimoire.Core.exitFunctions 12784107724853559328

MojoGrimoire.Core.environmentFunctions 4721056029018407674

MojoGrimoire.Core.clockFunctions 13843615247964427736
```
