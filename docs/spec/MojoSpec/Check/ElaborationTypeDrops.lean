import VersoManual
import MojoGrimoire.Check.ElaborationTypeDrops
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Destruction of typed storage" =>

:::moduleDocs (fingerprint := "13013814773966409348")
:::

:::readable MojoGrimoire.Check.TypeCleanup.Silent MojoGrimoire.Check.TypeCleanup.skip_flow MojoGrimoire.Check.TypeCleanup.skip_end MojoGrimoire.Check.TypeCleanup.allowed_drop (fingerprint := "13697014966240617849")
A state is quiet when its point is unreachable, or when types are validated without every check on. A quiet state skips the errors that only reachable flow reports. There, outside instantiation, ownership history does not prevent the end of a destructible root or field. Strict and conditional destruction both record which storage ended.
:::

:::readable MojoGrimoire.Check.TypeCleanup.silent_drop MojoGrimoire.Check.TypeCleanup.head_end MojoGrimoire.Check.TypeCleanup.end_schedule (fingerprint := "16672323261597642934")
Any sequence of such strict destructions preserves all visible declared types and accesses in both directions. The sequence may include the same location several times. Only the variable records can change. In reachable flow, destruction also depends on the initialization and assembly of the value.
:::
