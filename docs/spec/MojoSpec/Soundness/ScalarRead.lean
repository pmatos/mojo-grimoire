import VersoManual
import MojoGrimoire.Soundness.ScalarRead
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Evaluation of scalar literals and variables" =>

:::moduleDocs
:::

How a scalar variable is held, and the evaluation of scalar literals and
reads of scalar slots, including exhaustion of either of the finite budgets
of a run.

:::readable MojoGrimoire.Soundness.ScalarAccess
*Definition: how a scalar variable is held.* A scalar variable is held as an owned local or a `var` parameter, as a `read` parameter, or as a `mut` parameter. None is a reference bound with `ref`.
:::

:::readable MojoGrimoire.Soundness.ScalarAccess.notAlias
A local or a parameter of the fragment is no reference bound with `ref`.
:::

:::readable MojoGrimoire.Soundness.ReadsAs
A read-only computation returns the indicated value and preserves the machine, or stops when its fuel or depth budget is exhausted.
:::

:::readable MojoGrimoire.Soundness.readInt MojoGrimoire.Soundness.readBool
At every budget, evaluating an integer or Boolean literal gives its own scalar value if evaluation completes.
:::

:::readable MojoGrimoire.Soundness.readScalarSlot
A scalar slot whose reference resolves to a complete value can be read, with or without the elements of a list, and the read gives that value without changing the store.
:::

```pins
MojoGrimoire.Soundness.ScalarAccess 6546593601179981310

MojoGrimoire.Soundness.ScalarAccess.notAlias 5585989875931758494

MojoGrimoire.Soundness.ReadsAs 12746027245151985575

MojoGrimoire.Soundness.readInt 2616644577635866183

MojoGrimoire.Soundness.readBool 12825861945047400036

MojoGrimoire.Soundness.readScalarSlot 3147971706331452731
```
