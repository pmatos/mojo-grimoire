import VersoManual
import MojoGrimoire.Parse.Declares
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Variables that a body declares" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.stmtDeclares MojoGrimoire.Parse.blockDeclares
*Definition: the variables of a body.* A body declares a variable where one of its
statements does, also in a block of its own. A call `f[a](…)` in a body
that declares a variable `f` indexes that variable, though the program has a function of the name.
:::

```pins
MojoGrimoire.Parse.stmtDeclares 11819745769359485494

MojoGrimoire.Parse.blockDeclares 17540861021030575688
```
