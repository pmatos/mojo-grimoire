import VersoManual
import MojoGrimoire.Comptime.ParameterParts
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Subscripts whose index is a parameter in brackets: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.parameterPart?
*Rule: an index as a parameter.* When the struct of $`q` has the method
`__getitem_param__`, `q[i]` is `q.__getitem_param__[i]()` for an index $`i` that is known
before the program runs. For any other index `q[i]` is `q.__getitem__(i)` if there is one, and
`valueAsType` if there is none. In the same way `q.x` is `q.__getattr_param__["x"]()` when
the struct has no member $`x`.
:::

```pins
MojoGrimoire.Comptime.parameterPart? 15032539329735088085
```
