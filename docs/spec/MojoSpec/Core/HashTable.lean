import VersoManual
import MojoGrimoire.Core.HashTable
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The hash table" =>

:::moduleDocs
:::

A dictionary keeps its pairs, and a set its elements, in a hash table. A
loop over them follows the order in which the keys were first stored. When
they are copied or destroyed together, they are in the order of the slots
of the table, so the slots are part of what a program shows.

:::readable MojoGrimoire.Core.HashSlot MojoGrimoire.Core.HashSlot.isFree MojoGrimoire.Core.HashSlot.entry? MojoGrimoire.Core.HashSlot.map
*Definition: a slot.* A slot is free, when it was never used, or it holds an
entry with the hash of its key, or its entry was removed. An entry is a
pair of a dictionary, or an element of a set.
:::

:::readable MojoGrimoire.Core.HashTable MojoGrimoire.Core.HashTable.size MojoGrimoire.Core.HashTable.length MojoGrimoire.Core.HashTable.entry?
*Definition: a table.* A table is a sequence of slots, with the order in
which its entries were added. Its size is the number of its slots, and its
length the number of its entries.
:::

:::readable MojoGrimoire.Core.HashTable.entries MojoGrimoire.Core.HashTable.bySlot
*The two orders.* The entries in the order in which they were added are
those that a loop meets and that `print` writes. The entries in the order
of their slots are those that a copy copies, and that the end of the table
destroys.
:::

:::readable MojoGrimoire.Core.HashTable.slotsFor MojoGrimoire.Core.HashTable.slotsFor_room MojoGrimoire.Core.HashTable.ofSize MojoGrimoire.Core.HashTable.empty
*A new table.* All the slots of a new table are free. Its size is the least
power of two, but at least 16, of which the number of entries that it is
made for is at most $`7/8`. An empty dictionary and every set are made for
none, a dictionary literal for its pairs, and `Dict[K, V](capacity=n)` for
$`n`.
:::

:::readable MojoGrimoire.Core.HashTable.probe MojoGrimoire.Core.HashTable.candidates
*Finding a key.* A key with the hash $`h` is looked for from the slot
$`h \bmod \mathit{size}` on, round the end, up to the first free slot. Only
an entry whose hash is $`h` is compared with the key, by `__eq__`, and the
first one that is equal ends the search.
:::

:::readable MojoGrimoire.Core.HashTable.add MojoGrimoire.Core.HashTable.replace MojoGrimoire.Core.HashTable.remove MojoGrimoire.Core.HashTable.cleared
*Changing a table.*

- A new entry goes to the first free slot from $`h \bmod \mathit{size}` on,
  round the end, and after all the others in their order. It never goes to
  the slot of a removed entry.
- An entry that replaces one with an equal key takes its slot and its place
  in the order.
- The slot of an entry that is removed does not become free.
- Clearing a table frees all its slots and keeps its size.
:::

:::readable MojoGrimoire.Core.HashTable.withRoom MojoGrimoire.Core.HashTable.rebuilt
*Making room.* An operation that may add an entry first counts the slots
that are not free. When they are $`7/8` of all or more, it moves the
entries, in the order of their slots, to a new table. The new table has the
same size when at most $`7/16` of the slots hold an entry, and twice the
size otherwise. The entries keep the order in which they were added. This
happens before the operation looks for its key, so storing a key that is
already there can do it too.
:::

:::readable MojoGrimoire.Core.HashTable.mapSlots
*Copying a table.* A copy has the slots of the original, those of removed
entries included, and its order. The entries are copied in the order of
their slots.
:::

```pins

MojoGrimoire.Core.HashSlot 17786408970018154323

MojoGrimoire.Core.HashSlot.isFree 5280408655804312786

MojoGrimoire.Core.HashSlot.entry? 8602886899447767378

MojoGrimoire.Core.HashSlot.map 14507542722615733360

MojoGrimoire.Core.HashTable 17986179610605970332

MojoGrimoire.Core.HashTable.size 15748211869068394282

MojoGrimoire.Core.HashTable.length 3724488330891915207

MojoGrimoire.Core.HashTable.entry? 10641680601824594763

MojoGrimoire.Core.HashTable.entries 15775269717186659941

MojoGrimoire.Core.HashTable.bySlot 16978266553530156301

MojoGrimoire.Core.HashTable.slotsFor 14829601908584599838

MojoGrimoire.Core.HashTable.slotsFor_room 14565745771202485124

MojoGrimoire.Core.HashTable.ofSize 409212953760435564

MojoGrimoire.Core.HashTable.empty 6202451344584304301

MojoGrimoire.Core.HashTable.probe 8647338514141299428

MojoGrimoire.Core.HashTable.candidates 7198535816770859605

MojoGrimoire.Core.HashTable.add 3009123384422618347

MojoGrimoire.Core.HashTable.replace 8838130428297641724

MojoGrimoire.Core.HashTable.remove 2389547255479771285

MojoGrimoire.Core.HashTable.cleared 5495070256075265231

MojoGrimoire.Core.HashTable.withRoom 13353674736322381569

MojoGrimoire.Core.HashTable.rebuilt 13074395082024074144

MojoGrimoire.Core.HashTable.mapSlots 11436333648502092177
```
