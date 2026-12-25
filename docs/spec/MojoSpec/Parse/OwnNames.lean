import VersoManual
import MojoGrimoire.Parse.OwnNames
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Names declared again in one file" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.listedParams MojoGrimoire.Parse.InnerNames MojoGrimoire.Parse.headerNames MojoGrimoire.Parse.innerNames
*Definition: the names inside a declaration.* A declaration, or one inside it,
gives names to its parameters in brackets, to those in parentheses, to its
variables and nested functions, and to its constants.
:::

:::readable MojoGrimoire.Parse.declaresAgain MojoGrimoire.Parse.needsOwnNames
*Rule: names of the prelude, and names of an outer block.* A file may declare
any name of the prelude, and a function may declare again a name of the file or
of the prelude. In a file that declares a function `len`, `len(xs)` is a call of
that function everywhere, and in a function with `comptime Int = Bool` the
name `Int` is `Bool` from that line on. So these names are told apart as those of
several files are. A name of the file declared twice is an error that comes
before an error in the text of the file.
:::

```pins

MojoGrimoire.Parse.listedParams 12776393853451913821

MojoGrimoire.Parse.InnerNames 17449217058979978305

MojoGrimoire.Parse.headerNames 15998996893399762346

MojoGrimoire.Parse.innerNames 16322197893577111806

MojoGrimoire.Parse.declaresAgain 3868389378063121156

MojoGrimoire.Parse.needsOwnNames 11684856327572340332
```
