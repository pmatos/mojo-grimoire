import VersoManual
import MojoGrimoire.Comptime.ValueSubscripts
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Subscripts of a constant: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.valueSubscript?
*Rule: `X[a, b]` of a constant.* Where $`X` is a constant, or a parameter in brackets, that
stands for a value and not for a declaration, `X[a, b]` and `X[k=a]` are subscripts of that
value, and its `__getitem__` takes the indices. They need not be known before the program
runs.
:::

```pins
MojoGrimoire.Comptime.valueSubscript? 5813817510878504855
```
