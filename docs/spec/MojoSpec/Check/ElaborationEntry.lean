import VersoManual
import MojoGrimoire.Check.ElaborationEntry
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checking destruction on function entry" =>

:::moduleDocs (fingerprint := "1467877373283694443")
:::

:::readable MojoGrimoire.Check.EntryPreservation.Ready MojoGrimoire.Check.EntryPreservation.ReadyPlace MojoGrimoire.Check.EntryPreservation.ready_run MojoGrimoire.Check.EntryPreservation.ready_map MojoGrimoire.Check.EntryPreservation.ready_drops (fingerprint := "12161694341228511671")
A ready target is a whole, initialized variable held with owned or mutable access. Given a list of distinct places, block validation accepts the destruction statements that make ownership explicit if every selected target is ready. This holds for strict and conditional destruction, in either type or flow checking. Each checked destruction preserves the readiness of the other selected variables.
:::

:::readable MojoGrimoire.Check.EntryPreservation.paramName MojoGrimoire.Check.EntryPreservation.param_visible MojoGrimoire.Check.EntryPreservation.reverse_distinct MojoGrimoire.Check.EntryPreservation.ready_params MojoGrimoire.Check.EntryPreservation.owned_distinct MojoGrimoire.Check.EntryPreservation.distinct_of_check MojoGrimoire.Check.EntryPreservation.signature_distinct (fingerprint := "15610690411547932429")
After a signature checks, parameter names are distinct. All managed parameters eligible for destruction start in ready states, including after the reverse ordering in which validation initializes the function’s scope.
:::

:::readable MojoGrimoire.Check.EntryPreservation.drops_entry MojoGrimoire.Check.EntryPreservation.entry_accepts (fingerprint := "17037492858919501130")
Entry liveness selects which parameters die before the first statement. The local declarations collected from the function cannot add another destruction of a selected parameter. In the actual initial parameter state, checking this entire preamble succeeds for any body with distinct parameter names, independently of whether that body later checks.
:::

:::readable MojoGrimoire.Check.EntryPreservation.elabFun_empty_accepts (fingerprint := "4695505534609959664")
For an empty ordinary function, making ownership explicit can turn the empty body into a sequence of strict destructions of owned arguments. For every valid signature without an `out` result, block validation accepts the complete explicit block in the type and flow passes, with arbitrary parameter count and types. The enclosing function check still reports a missing return if the signature requires a result.
:::
