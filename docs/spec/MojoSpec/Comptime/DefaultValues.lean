import VersoManual
import MojoGrimoire.Comptime.DefaultValues
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Default values: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.defaultValue MojoGrimoire.Comptime.copyDefaults MojoGrimoire.Comptime.namedByDefaults
*Rule: the value of a default.* A default value is computed as a constant of the
type of its parameter, in the scope of its declaration: a parameter in brackets
and `Self` have the values that the call gives them. Naming a parameter of the
same function is `valueAsType`, and calling a function that raises is
`raisingCall`. A default value that calls its own function, directly or through
other default values, is `recursiveStruct`. These are errors of the declaration,
whether or not anything calls it. For `a: X = 5`, where the type `X` is a
parameter, whether `5` is an `X` is asked only of a call that leaves `a` out.
:::

```pins
MojoGrimoire.Comptime.defaultValue 11903944133940832853

MojoGrimoire.Comptime.copyDefaults 3669904031958379906

MojoGrimoire.Comptime.namedByDefaults 902360849212135256
```
