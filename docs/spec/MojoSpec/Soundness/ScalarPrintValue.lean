import VersoManual
import MojoGrimoire.Soundness.ScalarPrintValue
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Evaluating print used as a value" =>

:::moduleDocs
:::

In a program of the fragment, a call of the standard library's `print` used
as a value evaluates its arguments in order, writes their line and gives
`None`, and calls in the arguments may overwrite scalars in the
caller’s variables, including permitted fields.

:::readable MojoGrimoire.Soundness.partLoads_overwrite MojoGrimoire.Soundness.partsPrint MojoGrimoire.Soundness.emitRuns MojoGrimoire.Soundness.evalCall_print MojoGrimoire.Soundness.ScalarEvaluation.print
A part of a line that `print` writes still loads in a store that overwrites
the one it loaded in. Under the conditions of other calls, evaluating the
arguments of `print` in order gives parts that load in the store the last
argument leaves, overwriting only scalars in cells of the caller's
variables, and writing the line changes no cell. So `print`, used as a
value, writes its arguments' line and gives `None`, overwriting the store
for the caller's variables; as a value, an operand and a result, it has the
type `None`.
:::

```pins
MojoGrimoire.Soundness.partLoads_overwrite 12233879840716013782

MojoGrimoire.Soundness.partsPrint 11603519479764360496

MojoGrimoire.Soundness.emitRuns 16210381739123932294

MojoGrimoire.Soundness.evalCall_print 3079476218188509366

MojoGrimoire.Soundness.ScalarEvaluation.print 13851965158721493449
```
