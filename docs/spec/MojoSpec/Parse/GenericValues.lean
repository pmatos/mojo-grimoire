import VersoManual
import MojoGrimoire.Parse.GenericValues
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Generic functions as values: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.writtenArgument MojoGrimoire.Parse.genericValue? MojoGrimoire.Parse.instanceValue?
*Definition: a generic function as a value.* For a generic function `g` that no
variable hides, `g[A]` and `g[A, B]` are values: the instance that a call
`g[A](…)` runs, of the function type of that instance. The type arguments fill the
type parameters as in a call, by position or by keyword.
:::

```pins

MojoGrimoire.Parse.writtenArgument 591499626569050071

MojoGrimoire.Parse.genericValue? 9952977971257196865

MojoGrimoire.Parse.instanceValue? 893277299596010694
```
