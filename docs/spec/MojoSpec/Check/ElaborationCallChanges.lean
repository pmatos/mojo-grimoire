import VersoManual
import MojoGrimoire.Check.ElaborationCallChanges
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Mutable calls and reference invalidation" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.CallInput.invalidated_readonly
Identifying which existing references a change could invalidate leaves the state intact.
:::

:::readable MojoGrimoire.Check.CallInput.change_storage MojoGrimoire.Check.CallInput.changes_readonly MojoGrimoire.Check.CallInput.changed_storage
Mutable or reference arguments can invalidate an existing reference to an element within the changed value. The stale references and change history may change. The variable records, reachability and validation phase stay the same.
:::

:::readable MojoGrimoire.Check.CallInput.ref_result_readonly MojoGrimoire.Check.CallInput.inst_storage
Using a reference result as a value requires its result type to permit implicit copying. A successful result check preserves its state. Recording a body for instantiation preserves the variable records, phase and reachability.
:::

```pins
MojoGrimoire.Check.CallInput.invalidated_readonly 14051590959327824317

MojoGrimoire.Check.CallInput.change_storage 592938786678305369

MojoGrimoire.Check.CallInput.changes_readonly 15252838701317069269

MojoGrimoire.Check.CallInput.changed_storage 1011276712198477958

MojoGrimoire.Check.CallInput.ref_result_readonly 1893217185520447463

MojoGrimoire.Check.CallInput.inst_storage 15953445632599864626
```
