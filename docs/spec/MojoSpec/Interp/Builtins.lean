import VersoManual
import MojoGrimoire.Interp.Builtins
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The standard library's builtins" =>

:::moduleDocs
:::

The value that a call of one of the standard library's builtins gives, and
what a `print` statement does: `len` of a list or of an `Int`, and `print`,
which writes its arguments' line and gives `None`.

:::readable MojoGrimoire.Interp.lenOf MojoGrimoire.Interp.printResult MojoGrimoire.Interp.printStmt
*Definition: the value of a builtin.* `len` gives the number of elements of a list, and `1` of an `Int`. A call of `print` that gives a value writes its arguments' line, then destroys and drops what the call's surroundings say, and gives `None`; as a statement it writes the line and keeps the variables.
:::

```pins
MojoGrimoire.Interp.lenOf 5980776447708320064

MojoGrimoire.Interp.printResult 11175481962587219897

MojoGrimoire.Interp.printStmt 679369075834162172
```
