import VersoManual
import MojoGrimoire.Check.ElaborationTypeDrops
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Destruction of typed storage" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.TypeCleanup.Silent MojoGrimoire.Check.TypeCleanup.skip_flow MojoGrimoire.Check.TypeCleanup.skip_end MojoGrimoire.Check.TypeCleanup.allowed_drop
A state is quiet when its point is unreachable, or when types are validated without every check on. A quiet state skips the errors that only reachable flow reports. There, outside instantiation, ownership history does not prevent the end of a destructible root or field. Strict and conditional destruction both record which storage ended.
:::

:::readable MojoGrimoire.Check.TypeCleanup.silent_drop MojoGrimoire.Check.TypeCleanup.head_end MojoGrimoire.Check.TypeCleanup.end_schedule
Any sequence of such strict destructions preserves all visible declared types and accesses in both directions. The sequence may include the same location several times. Only the variable records can change. In reachable flow, destruction also depends on the initialization and assembly of the value.
:::

```pins
MojoGrimoire.Check.TypeCleanup.Silent 4027978203047773704

MojoGrimoire.Check.TypeCleanup.skip_flow 8048939669889070839

MojoGrimoire.Check.TypeCleanup.skip_end 438730848668570894

MojoGrimoire.Check.TypeCleanup.allowed_drop 14835782791905436920

MojoGrimoire.Check.TypeCleanup.silent_drop 14349056796505150415

MojoGrimoire.Check.TypeCleanup.head_end 2289449943427247048

MojoGrimoire.Check.TypeCleanup.end_schedule 17039753542028402769
```
