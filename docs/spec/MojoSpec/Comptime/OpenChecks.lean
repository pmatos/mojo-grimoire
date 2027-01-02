import VersoManual
import MojoGrimoire.Comptime.OpenChecks
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The errors of a function type with brackets: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.undeclared? MojoGrimoire.Comptime.readOpenType MojoGrimoire.Comptime.openTypeError? MojoGrimoire.Comptime.anyValue
*Rule: where it is checked.* A function type with parameters in brackets is checked once, for all values of its parameters, where a declaration first names it. A name that nothing
declares is `unknownVariable`, two parameters of one name are `duplicate`, a default value of another type is `typeMismatch`, and a parameter without one after a parameter with one is
`invalidParameter`. An argument with no name that follows one with a name is `invalidType`. The types of the arguments and of the
result may rely on the claims of the type.
:::

```pins
MojoGrimoire.Comptime.undeclared? 15095803698777367943

MojoGrimoire.Comptime.readOpenType 13696304917045016199

MojoGrimoire.Comptime.openTypeError? 2294388807579894215

MojoGrimoire.Comptime.anyValue 15349625052729619933
```
