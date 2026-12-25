import VersoManual
import MojoGrimoire.Interp.HeldComparison
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Comparisons of views and pointers in lists and arrays" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Interp.heldComparison? MojoGrimoire.Interp.addressed MojoGrimoire.Interp.heldComparison
*Rule: sequences of pointers.* Two lists or arrays of pointers are equal when they have the same length and hold
the same addresses in order. Two arrays of pointers are ordered by the first pair of addresses that differs. For
$`\mathit{xs}` the array of the pointers to `c[0]` and `c[1]`, and $`\mathit{ys}` the array of the same two in the
other order, $`\mathit{xs} < \mathit{ys}` holds.
:::

```pins
MojoGrimoire.Interp.heldComparison? 0

MojoGrimoire.Interp.addressed 0

MojoGrimoire.Interp.heldComparison 0
```
