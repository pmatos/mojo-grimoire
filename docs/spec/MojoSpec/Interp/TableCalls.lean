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
which their pairs were added, those emptied since included. The two numbers say whether the slot is free,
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
The empty string is part of every string.
:::

```pins
MojoGrimoire.Interp.encodeTable 12441669878353236635

MojoGrimoire.Interp.decodeSlots 6329084886728183914

MojoGrimoire.Interp.decodeTable 9023797113472771923

MojoGrimoire.Interp.positionOf 483079630753108624

MojoGrimoire.Interp.slotAt 15167727253545818437

MojoGrimoire.Interp.movesOf 1246583397760311026

MojoGrimoire.Interp.tableResult 7288399689705862938
```
