import VersoManual
import MojoGrimoire.Interp.TableCalls
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The table operations" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Interp.encodeTable MojoGrimoire.Interp.decodeSlots MojoGrimoire.Interp.decodeTable
*Definition: a table as a list.* The list has the number of slots, then two
numbers for each slot, and then the numbers of the slots in the order in
which their pairs were added. The two numbers say whether the slot is free,
was emptied or holds a pair, and give the hash of its key.
:::

:::readable MojoGrimoire.Interp.positionOf MojoGrimoire.Interp.slotAt MojoGrimoire.Interp.movesOf
*Definition: positions.* The position of a pair is the number of full slots
before its own. When a table is built again, its pairs are taken from the
old list one by one, in the order of their new slots.
:::

:::readable MojoGrimoire.Interp.tableResult
*Definition: the value of a table operation.* Each operation is one of those
defined for hash tables in `MojoGrimoire.Core.HashTable`, on the table that the list stands for.
:::

```pins

MojoGrimoire.Interp.encodeTable 937203148514052298

MojoGrimoire.Interp.decodeSlots 6601673509345407754

MojoGrimoire.Interp.decodeTable 3019394652282864065

MojoGrimoire.Interp.positionOf 5720549311670749384

MojoGrimoire.Interp.slotAt 4197272142367165831

MojoGrimoire.Interp.movesOf 11473717650264487174

MojoGrimoire.Interp.tableResult 2731255829194500556
```
