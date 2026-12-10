import VersoManual
import MojoGrimoire.Check.ElaborationEntry
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checking destruction on function entry" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.EntryPreservation.Ready MojoGrimoire.Check.EntryPreservation.ReadyPlace MojoGrimoire.Check.EntryPreservation.ready_run MojoGrimoire.Check.EntryPreservation.ready_map MojoGrimoire.Check.EntryPreservation.ready_drops
A ready target is a whole, initialized variable held with owned or mutable access. Given a list of distinct places, block validation accepts the destruction statements that make ownership explicit if every selected target is ready. This holds for strict and conditional destruction, in either type or flow checking. Each checked destruction preserves the readiness of the other selected variables.
:::

:::readable MojoGrimoire.Check.EntryPreservation.paramName MojoGrimoire.Check.EntryPreservation.param_visible MojoGrimoire.Check.EntryPreservation.reverse_distinct MojoGrimoire.Check.EntryPreservation.ready_params MojoGrimoire.Check.EntryPreservation.owned_distinct MojoGrimoire.Check.EntryPreservation.distinct_of_check MojoGrimoire.Check.EntryPreservation.signature_distinct
After a signature checks, parameter names are distinct. All managed parameters eligible for destruction start in ready states, including after the reverse ordering in which validation initializes the function’s scope.
:::

:::readable MojoGrimoire.Check.EntryPreservation.drops_entry MojoGrimoire.Check.EntryPreservation.entry_accepts
Entry liveness selects which parameters die before the first statement. The local declarations collected from the function cannot add another destruction of a selected parameter. In the actual initial parameter state, checking this entire preamble succeeds for any body with distinct parameter names, independently of whether that body later checks.
:::

:::readable MojoGrimoire.Check.EntryPreservation.elabFun_empty_accepts
For an empty ordinary function, making ownership explicit can turn the empty body into a sequence of strict destructions of owned arguments. For every valid signature without an `out` result, block validation accepts the complete explicit block in the type and flow passes, with arbitrary parameter count and types. The enclosing function check still reports a missing return if the signature requires a result.
:::

```pins
MojoGrimoire.Check.EntryPreservation.Ready 17944387393351417807

MojoGrimoire.Check.EntryPreservation.ReadyPlace 4572391721411072922

MojoGrimoire.Check.EntryPreservation.ready_run 14877194198567004886

MojoGrimoire.Check.EntryPreservation.ready_drops 15855682720836611905

MojoGrimoire.Check.EntryPreservation.paramName 9675910521382156239

MojoGrimoire.Check.EntryPreservation.param_visible 5172053901165610316

MojoGrimoire.Check.EntryPreservation.reverse_distinct 888313234996889021

MojoGrimoire.Check.EntryPreservation.ready_params 17386016256390939124

MojoGrimoire.Check.EntryPreservation.owned_distinct 12531233383873855799

MojoGrimoire.Check.EntryPreservation.distinct_of_check 16108449364041750714

MojoGrimoire.Check.EntryPreservation.signature_distinct 15381489973275331454

MojoGrimoire.Check.EntryPreservation.drops_entry 17543178467615350311

MojoGrimoire.Check.EntryPreservation.entry_accepts 16424005327822033066

MojoGrimoire.Check.EntryPreservation.elabFun_empty_accepts 4695505534609959664

MojoGrimoire.Check.EntryPreservation.ready_map 10184062730952361873
```
