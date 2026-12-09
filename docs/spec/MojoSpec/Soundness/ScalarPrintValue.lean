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
`None`, and their calls overwrite only scalars in cells of the caller's
variables.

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
MojoGrimoire.Soundness.partLoads_overwrite 11609352844543958243

MojoGrimoire.Soundness.partsPrint 14742730504451825651

MojoGrimoire.Soundness.emitRuns 16210381739123932294

MojoGrimoire.Soundness.evalCall_print 3550295612272715897

MojoGrimoire.Soundness.ScalarEvaluation.print 6521590940534844792
```
