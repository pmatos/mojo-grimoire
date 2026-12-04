import VersoManual
import MojoGrimoire.Check.ElaborationCallOrder
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Order and retries in argument validation" =>

:::moduleDocs (fingerprint := "7032154207987796058")
:::

:::readable MojoGrimoire.Check.CallInput.no_reject_after MojoGrimoire.Check.CallInput.typed_first_ok MojoGrimoire.Check.CallInput.copy_last_ok MojoGrimoire.Check.CallInput.exclusive_state MojoGrimoire.Check.CallInput.order_ok (fingerprint := "8415300519456243733")
An accepted call has passed its ordinary parameter matching and exclusivity requirements. Retrying a failed type check or implicit copy can change which error is reported. A successful call retains the original matching result and change marks.
:::

:::readable MojoGrimoire.Check.CallInput.location_state MojoGrimoire.Check.CallInput.inplace_state MojoGrimoire.Check.CallInput.reject_called_state MojoGrimoire.Check.CallInput.type_first_state MojoGrimoire.Check.CallInput.passed_state (fingerprint := "17332935283015830248")
Taking argument locations, testing the receiver of an in-place operation, asking whether a name is shadowed and probing types ahead of the arguments preserve the starting state on success.
:::
