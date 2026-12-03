import VersoManual
import MojoGrimoire.Soundness.ScalarRead
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Evaluation of scalar literals and variables" =>

:::moduleDocs (fingerprint := "17041487213726078867")
:::

Scalar literals and variable reads in the executable evaluator, including
exhaustion of either of its finite budgets.

:::readable MojoGrimoire.Soundness.ReadsAs (fingerprint := "12746027245151985575")
A read-only computation returns the indicated value and preserves the machine, or stops when its fuel or depth budget is exhausted.
:::

:::readable MojoGrimoire.Soundness.readInt MojoGrimoire.Soundness.readBool (fingerprint := "15538748193160144584")
At every budget, evaluating an integer or Boolean literal gives its own scalar value if evaluation completes.
:::

:::readable MojoGrimoire.Soundness.readScalarSlot MojoGrimoire.Soundness.readVariable (fingerprint := "8668591392596542848")
The executable strict read of a scalar slot returns the value it contains. In an agreeing frame, evaluating a live scalar variable that the checker knows to be initialized returns a scalar of its checked type or exhausts a budget.
:::
