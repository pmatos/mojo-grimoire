import VersoManual
import MojoGrimoire.Check.ElaborationTempAllocation
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Numbering temporary reference origins" =>

:::moduleDocs (fingerprint := "13962993109729447483")
:::

:::readable MojoGrimoire.Check.TempPrefixPreservation.OriginType MojoGrimoire.Check.TempPrefixPreservation.paramTypes MojoGrimoire.Check.TempPrefixPreservation.paramTypes_permitted (fingerprint := "6588047995247386279")
A hidden cell takes its type from a resolved parameter whose name occurs in the returned reference’s origin list. A parameter outside that list contributes no cell.
:::

:::readable MojoGrimoire.Check.TempPrefixPreservation.Allocates MojoGrimoire.Check.TempPrefixPreservation.Allocates.trans MojoGrimoire.Check.TempPrefixPreservation.preserves (fingerprint := "10576514543569525802")
Within one statement, each new cell receives the current number before the counter advances. Allocations in successive operands compose in their evaluation order.
:::

:::readable MojoGrimoire.Check.TempPrefixPreservation.expr_allocates MojoGrimoire.Check.TempPrefixPreservation.place_allocates MojoGrimoire.Check.TempPrefixPreservation.args_allocates MojoGrimoire.Check.TempPrefixPreservation.wrapLateGetters_allocates (fingerprint := "12580776065313409156")
The same numbering applies to each nested expression, argument and index. In particular, cells created within an argument precede the cell holding that argument itself.
:::

:::readable MojoGrimoire.Check.TempPrefixPreservation.tempName_injective MojoGrimoire.Check.TempPrefixPreservation.Allocates.counters MojoGrimoire.Check.TempPrefixPreservation.Allocates.bounded (fingerprint := "15188978444026743005")
Different counter values give different temporary names. The counter never decreases, and every cell issued from an empty list has a number strictly below the final counter.
:::
