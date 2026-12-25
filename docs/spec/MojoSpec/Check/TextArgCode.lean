import VersoManual
import MojoGrimoire.Check.TextArgCode
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The arguments of a writer of text" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.textArgCode MojoGrimoire.Check.decodeTextArg MojoGrimoire.Check.textArgOfCode
*Notation: the types of the arguments.* The name of a call of `join` or `format` holds a
code for the type of each argument. A literal, a `StaticString` and a view of a text have
the code of a `String`, since each is written as its text. A list of views, or of values
of `StaticString`, has a code of its own.
:::

```pins

MojoGrimoire.Check.textArgCode 16638865169252712518

MojoGrimoire.Check.decodeTextArg 1938238140544091707

MojoGrimoire.Check.textArgOfCode 17247321650841896181
```
