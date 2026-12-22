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

MojoGrimoire.Core.HashSlot.isFree 1029315975651295420

MojoGrimoire.Core.HashSlot.entry? 13553826202254344702

MojoGrimoire.Core.HashSlot.map 13668624692958173781

MojoGrimoire.Core.HashTable 17986179610605970332

MojoGrimoire.Core.HashTable.size 2811250560113220551

MojoGrimoire.Core.HashTable.length 16116751193156804219

MojoGrimoire.Core.HashTable.entry? 13556339015159558247

MojoGrimoire.Core.HashTable.entries 12160042231773035948

MojoGrimoire.Core.HashTable.bySlot 6878067864146026013

MojoGrimoire.Core.HashTable.slotsFor 5461774272884658027

MojoGrimoire.Core.HashTable.slotsFor_room 14565745771202485124

MojoGrimoire.Core.HashTable.ofSize 895837311242566850

MojoGrimoire.Core.HashTable.empty 14928609198788842077

MojoGrimoire.Core.HashTable.probe 12161852197066001876

MojoGrimoire.Core.HashTable.candidates 12532016136280815730

MojoGrimoire.Core.HashTable.add 10583548445562516266

MojoGrimoire.Core.HashTable.replace 851951562536008009

MojoGrimoire.Core.HashTable.remove 17428041946697393004

MojoGrimoire.Core.HashTable.cleared 6590128181935394620

MojoGrimoire.Core.HashTable.withRoom 12806943802258961908

MojoGrimoire.Core.HashTable.rebuilt 7300551245702033950

MojoGrimoire.Core.HashTable.mapSlots 2105071802994655443
```
