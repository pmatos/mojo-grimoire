import VersoManual
import MojoGrimoire.Soundness.ScalarRead
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Evaluation of scalar literals and variables" =>

:::moduleDocs (fingerprint := "16785448872759559785")
:::

How a scalar variable is held, and the evaluation of scalar literals and
reads of scalar slots, including exhaustion of either of the finite budgets
of a run.

:::readable MojoGrimoire.Soundness.ScalarAccess (fingerprint := "6546593601179981310")
*Definition: how a scalar variable is held.* A scalar variable is held as an owned local or a `var` parameter, as a `read` parameter, or as a `mut` parameter. None is a reference bound with `ref`.
:::

:::readable MojoGrimoire.Soundness.ReadsAs (fingerprint := "12746027245151985575")
A read-only computation returns the indicated value and preserves the machine, or stops when its fuel or depth budget is exhausted.
:::

:::readable MojoGrimoire.Soundness.readInt MojoGrimoire.Soundness.readBool (fingerprint := "15538748193160144584")
At every budget, evaluating an integer or Boolean literal gives its own scalar value if evaluation completes.
:::

:::readable MojoGrimoire.Soundness.readScalarSlot (fingerprint := "3147971706331452731")
A scalar slot whose reference resolves to a complete value can be read, with or without the elements of a list, and the read gives that value without changing the store.
:::
