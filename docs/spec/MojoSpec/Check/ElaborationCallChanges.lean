import VersoManual
import MojoGrimoire.Check.ElaborationCallChanges
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Mutable calls and reference invalidation" =>

:::moduleDocs (fingerprint := "5318077724400944061")
:::

:::readable MojoGrimoire.Check.CallInput.invalidated_readonly (fingerprint := "14051590959327824317")
Identifying which existing references a change could invalidate leaves the state intact.
:::

:::readable MojoGrimoire.Check.CallInput.change_storage MojoGrimoire.Check.CallInput.changes_readonly MojoGrimoire.Check.CallInput.changed_storage (fingerprint := "17224745143500064650")
Mutable or reference arguments can invalidate an existing reference to an element within the changed value. The stale references and change history may change. The variable records, reachability and validation phase stay the same.
:::

:::readable MojoGrimoire.Check.CallInput.ref_result_readonly MojoGrimoire.Check.CallInput.inst_storage (fingerprint := "1399100117886896082")
Using a reference result as a value requires its result type to permit implicit copying. A successful result check preserves its state. Recording a body for instantiation preserves the variable records, phase and reachability.
:::
