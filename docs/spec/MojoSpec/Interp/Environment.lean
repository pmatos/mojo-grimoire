import VersoManual
import MojoGrimoire.Interp.Environment
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Variables in the memory of the program: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Interp.variableOf MojoGrimoire.Interp.readVariables MojoGrimoire.Interp.releaseVariable MojoGrimoire.Interp.keepVariable
*Rule: a variable that lies in memory.* `putenv` does not copy its text
`NAME=value`. It keeps the address, so what the program writes there later changes
the variable, its name too. `getenv` gives an address in such a text, and the same
one each time. A new value by `setenv` or `unsetenv` goes elsewhere, and what the
program writes to the old text changes nothing any more. The variables that lie in
memory are read again at each use of the environment.
:::

```pins

MojoGrimoire.Interp.variableOf 5531805166997528707

MojoGrimoire.Interp.readVariables 7001504685877226796

MojoGrimoire.Interp.releaseVariable 16671824019203506010

MojoGrimoire.Interp.keepVariable 927366677043048596
```
