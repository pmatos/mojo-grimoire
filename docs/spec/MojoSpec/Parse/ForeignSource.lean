import VersoManual
import MojoGrimoire.Parse.ForeignSource
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Numbers of errors: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.errorWords MojoGrimoire.Parse.errorConstants
*Definition: the names of errors.* `ErrNo.ENOENT` and its like are the errors of
the system by name. Two names may have one number.
:::

:::readable MojoGrimoire.Parse.errorSource MojoGrimoire.Parse.errorSources
*Definition: `ErrNo`.* The type holds a number, prints as the message of the error,
and compares by the number. `get_errno` gives the number of the last error of a C
function, and `set_errno` sets it.
:::

:::readable MojoGrimoire.Parse.bindErrorPlace MojoGrimoire.Parse.bindError
*Rule: a name of an error.* The name of an error stands for a new value of
`ErrNo` with its number.
:::

```pins
MojoGrimoire.Parse.errorWords 14176863793687466805

MojoGrimoire.Parse.errorConstants 9436797219463016925

MojoGrimoire.Parse.errorSource 1024101751882261596

MojoGrimoire.Parse.errorSources 4065543668893277649

MojoGrimoire.Parse.bindErrorPlace 17480791017082479386

MojoGrimoire.Parse.bindError 8969724152724240563
```
