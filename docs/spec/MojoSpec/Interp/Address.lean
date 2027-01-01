import VersoManual
import MojoGrimoire.Interp.Address
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "From places to addresses and back" =>

:::moduleDocs
:::

`Int(p)` gives the address of the target of the pointer `p`, and
`Pointer[T, o](unsafe_from_address=n)` gives a pointer to the value at the
address `n`.

:::readable MojoGrimoire.Interp.partDepth MojoGrimoire.Interp.strideOf MojoGrimoire.Interp.entryStart MojoGrimoire.Interp.newEntry MojoGrimoire.Interp.locationStart
*Definition: the address of a variable.* A variable keeps its address as long as
it lives. The value in it may change.
:::

:::readable MojoGrimoire.Interp.bufferStart
*Definition: the address of a list's elements.* The first element of a list lies
at the start of the list's memory. When the list needs more room, or gives
room up, its elements move to new memory, and the addresses of the old one lead to
nothing.
:::

:::readable MojoGrimoire.Interp.textStart
*Definition: the address of a text.* The bytes of a String lie in a row, and
after the last one there is a zero byte. They have their address as long as the
String stays where it is.
:::

:::readable MojoGrimoire.Interp.rootType MojoGrimoire.Interp.partAddress MojoGrimoire.Interp.addressOf
*Rule: the address of a part.* The address of a field is that of its struct plus
the offset of the field. The element $`i` of an array, of a list or of a view of
them lies $`i` times the size of an element after the first.
:::

:::readable MojoGrimoire.Interp.zeroOf MojoGrimoire.Interp.settleReserved
*Rule: the type of reserved memory.* Memory from the system has no type at
first. The first read or write in it says which values it holds: from its start
to its end, values of that type, each of zero bytes. When the address used is
not a multiple of the type's size away from the start, the memory holds bytes. A
later use may have another type, and goes through the bytes.

A number of zero bytes is 0, a Bool is `False`, and a pointer is one to the
address 0. A list, a String or an `Optional` has no value of zero bytes.
:::

:::readable MojoGrimoire.Interp.unnoted
*Rule: first uses and threads.* The first use of new memory touches only the bytes that it reads or writes, so two
threads may use different parts of it at the same time. To ask for the address of an element does not change the list.
:::

:::readable MojoGrimoire.Interp.heldIn MojoGrimoire.Interp.checkAround MojoGrimoire.Interp.noteBytes MojoGrimoire.Interp.makePlace
*Rule: a place in raw memory.* `unsafe_write` of a value that no numbers can show, such as a list or a
struct with a String, makes a place for it in the memory that the pointer leads into. That memory holds nothing at
these addresses from then on, and all of it that lies elsewhere stays, also for other threads. When the value of a variable or a list around the place is gone, so is the place.
Memory from the system is there until the program gives it back.
:::

:::readable MojoGrimoire.Interp.ownMemory
*Rule: copies.* A write through the address of an element of a list does not
change a copy of the list.
:::

:::readable MojoGrimoire.Interp.bufferHome MojoGrimoire.Interp.noValue MojoGrimoire.Interp.placeAt
*Rule: the target of an address.* A pointer with an address points to the part
of the wanted type at that address, or to its bytes. The program stops
when there is no value of the program: when the address is not that of
any memory, when the value was moved, destroyed or replaced by a list with other
memory, or when the value there needs fewer bytes than the wanted type. This holds for a
write too, with two exceptions. An element of a list that holds no value yet, or no longer, takes one from any write,
and so does memory from `alloc` or `malloc`, at any type of numbers; a read of what was never written is
outside the subset. And `unsafe_write` may write to memory of an array that has room for a value and
holds none, and makes a place for a value that the bytes there cannot show.

Real programs have no defined meaning in these cases, so the end of
the program is no prediction of what they do.
:::

```pins
MojoGrimoire.Interp.ownMemory 9565698581574526094

MojoGrimoire.Interp.zeroOf 15982544447559815676

MojoGrimoire.Interp.settleReserved 3895083549562182321

MojoGrimoire.Interp.partDepth 774444776378032844

MojoGrimoire.Interp.strideOf 3808489646863967793

MojoGrimoire.Interp.entryStart 8809617462648734946

MojoGrimoire.Interp.newEntry 15614115877024186822

MojoGrimoire.Interp.locationStart 10671869767878923900

MojoGrimoire.Interp.bufferStart 3852711546752763578

MojoGrimoire.Interp.textStart 9143152421232999222

MojoGrimoire.Interp.rootType 8354787986516407671

MojoGrimoire.Interp.partAddress 5095752793738275708

MojoGrimoire.Interp.addressOf 3272737699463493594

MojoGrimoire.Interp.bufferHome 14564538666360951010

MojoGrimoire.Interp.noValue 5635338432059573114

MojoGrimoire.Interp.placeAt 14530481235419306008

MojoGrimoire.Interp.heldIn 10382374609733437218

MojoGrimoire.Interp.checkAround 241884568354275305

MojoGrimoire.Interp.makePlace 15956228253536848647
MojoGrimoire.Interp.unnoted 12332994826572766545

MojoGrimoire.Interp.noteBytes 17026447264860726211

```
