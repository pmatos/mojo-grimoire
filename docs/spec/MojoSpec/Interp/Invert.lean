import VersoManual
import MojoGrimoire.Interp.Invert
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Inverting a struct's test: readable blocks" =>

:::moduleDocs
:::

How `not` inverts the result of a struct's test.

:::readable MojoGrimoire.Interp.invertStruct MojoGrimoire.Interp.invertedResult
*Definition: inversion.* Inversion acts directly on an $`\mathsf{Int}` or
a $`\mathsf{Bool}`. For a test that gives a struct, it calls the struct's
$`\mathtt{\_\_invert\_\_}` in place on a reference that the test gives,
or on the value that the test made, which dies once the call is done.
:::

```pins
MojoGrimoire.Interp.invertStruct 16343036452461157678

MojoGrimoire.Interp.invertedResult 10802751608149610369
```
