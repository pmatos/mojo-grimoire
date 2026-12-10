import VersoManual
import MojoGrimoire.Check.ElaborationTempAllocation
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Numbering temporary reference origins" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.TempPrefixPreservation.OriginType MojoGrimoire.Check.TempPrefixPreservation.paramTypes MojoGrimoire.Check.TempPrefixPreservation.paramTypes_permitted
A hidden cell takes its type from a resolved parameter whose name occurs in the returned reference’s origin list. A parameter outside that list contributes no cell.
:::

:::readable MojoGrimoire.Check.TempPrefixPreservation.Allocates MojoGrimoire.Check.TempPrefixPreservation.Allocates.trans MojoGrimoire.Check.TempPrefixPreservation.preserves
Within one statement, each new cell receives the current number before the counter advances. Allocations in successive operands compose in their evaluation order.
:::

:::readable MojoGrimoire.Check.TempPrefixPreservation.expr_allocates MojoGrimoire.Check.TempPrefixPreservation.place_allocates MojoGrimoire.Check.TempPrefixPreservation.args_allocates MojoGrimoire.Check.TempPrefixPreservation.wrapLateGetters_allocates
The same numbering applies to each nested expression, argument and index. In particular, cells created within an argument precede the cell holding that argument itself.
:::

:::readable MojoGrimoire.Check.TempPrefixPreservation.tempName_injective MojoGrimoire.Check.TempPrefixPreservation.Allocates.counters MojoGrimoire.Check.TempPrefixPreservation.Allocates.bounded
Different counter values give different temporary names. The counter never decreases, and every cell issued from an empty list has a number strictly below the final counter.
:::

```pins
MojoGrimoire.Check.TempPrefixPreservation.OriginType 8173499078056302970

MojoGrimoire.Check.TempPrefixPreservation.paramTypes 14180584469285621055

MojoGrimoire.Check.TempPrefixPreservation.paramTypes_permitted 750467364097673122

MojoGrimoire.Check.TempPrefixPreservation.Allocates 16755176185340251386

MojoGrimoire.Check.TempPrefixPreservation.Allocates.trans 7681680730485763783

MojoGrimoire.Check.TempPrefixPreservation.preserves 13703740189702518055

MojoGrimoire.Check.TempPrefixPreservation.expr_allocates 6829309205736930008

MojoGrimoire.Check.TempPrefixPreservation.place_allocates 14839256170648401765

MojoGrimoire.Check.TempPrefixPreservation.args_allocates 11471492698964331547

MojoGrimoire.Check.TempPrefixPreservation.tempName_injective 7682402506805133735

MojoGrimoire.Check.TempPrefixPreservation.Allocates.counters 2229893634211434798

MojoGrimoire.Check.TempPrefixPreservation.Allocates.bounded 7463254379499777952

MojoGrimoire.Check.TempPrefixPreservation.wrapLateGetters_allocates 13660381775814676729
```
