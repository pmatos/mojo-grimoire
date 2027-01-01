import VersoManual
import MojoGrimoire.Interp.AddressBook
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The address book" =>

:::moduleDocs
:::

A program can ask where a value is. The answer is a number, the address of the
value, and a pointer can be made of such a number again. Which numbers a
program sees is not defined. The following is: each part of a value lies at the
address of the whole plus the offset that the layout of its type gives, and an
address leads back to the value as long as the value is there.

:::readable MojoGrimoire.Interp.Clearing MojoGrimoire.Interp.AddressEntry MojoGrimoire.Interp.firstAddress MojoGrimoire.Interp.AddressBook MojoGrimoire.Interp.AddressBook.ofStructs MojoGrimoire.Interp.AddressBook.add
*Definition: the address book.* An entry says which addresses the memory of a
variable has, or the memory with the elements of a list. It gives the first
address, the number of bytes, the type of what lies there and its place in the
store. A variable, or a list's memory, has an entry from the time that the
program first asks for its address. No address is used twice, so an address of a
value that is gone never leads to another value. After each entry some addresses stay
unused.

Memory that the program asked the system for has an entry too. It can be given
back in parts, and the entry names the ranges that are gone. It also says what the
memory holds after the program says that it does not need it for now. Memory of C's `malloc`
holds no values at first. A value put into the memory of another entry lies inside that
one. Values get addresses from 2^45 on, so that the lower
ones are free for a program that chooses the addresses of memory from the system.

Each entry starts at an address that is a multiple of 64 and of the alignment of
its type.
:::

:::readable MojoGrimoire.Interp.AddressBook.stride MojoGrimoire.Interp.AddressBook.alignment MojoGrimoire.Interp.AddressBook.field
*Definition: sizes and offsets.* `size_of[T]()`, `align_of[T]()` and the place
of each field follow from the layout of the type. What an `Optional` or a `Variant` may hold
lies at its start.
:::

:::readable MojoGrimoire.Interp.AddressBook.bisect MojoGrimoire.Interp.AddressBook.find
*Definition: looking up an address.* The entry of an address is the last one
that starts at the address or before it, if the address is not past its end. The
address just after the last element of a list belongs to the list's memory.
:::

:::readable MojoGrimoire.Interp.AddressBook.within MojoGrimoire.Interp.AddressBook.addAt
*Definition: memory at a chosen address.* An entry for such memory goes to its
place in the order of the addresses. When it lies in a gap of older memory that
was given back in parts, the older entry goes on after it.
:::

:::readable MojoGrimoire.Interp.AddressBook.plainTy MojoGrimoire.Interp.AddressBook.pathTo
*Definition: the part at an address.* A struct and its first field have one
address. The type of the pointer says which of them is meant: the target is
the outermost part of that type that starts at the address. The origin in the type of a
pointer makes no difference to what is in memory.
:::

:::readable MojoGrimoire.Interp.AddressBook.nicheStart MojoGrimoire.Interp.AddressBook.numbersIn MojoGrimoire.Interp.AddressBook.partsOf MojoGrimoire.Interp.AddressBook.window
*Definition: the bytes at an address.* When no part of the wanted type starts at the
address, the target is made of the bytes that follow it (`Window`).
Both types must consist of numbers and `Bool` values, alone or in structs and
arrays. Bytes of a list, a text, a pointer or an `Optional` are outside the subset. But an `Optional` of a descriptor of
a file, or of a tuple with one, has the bytes of what it holds, and the number in it is -1 when it is empty.
:::

:::readable MojoGrimoire.Interp.Value.apart
*Definition: the memory of a copy.* A copy of a list, or of a value that holds
one, has memory of its own.
:::

:::readable MojoGrimoire.Interp.Value.mayHoldList MojoGrimoire.Interp.Value.bufferPath
*Definition: finding a list's memory.* The elements of a list keep their
addresses when the list moves to another variable, another list or a field. The
list is then found by the number that its memory has in the book.
:::

```pins
MojoGrimoire.Interp.AddressEntry 8140162420856018738

MojoGrimoire.Interp.Value.apart 15165828571731078140

MojoGrimoire.Interp.AddressBook 4477365380028808818

MojoGrimoire.Interp.AddressBook.ofStructs 1105617520306797964

MojoGrimoire.Interp.AddressBook.add 17732004938539522985

MojoGrimoire.Interp.AddressBook.stride 8016048956071042742

MojoGrimoire.Interp.AddressBook.alignment 5378394268137989319

MojoGrimoire.Interp.AddressBook.field 13778929205007621225

MojoGrimoire.Interp.AddressBook.bisect 6964777580311759568

MojoGrimoire.Interp.AddressBook.find 11361318566510487964

MojoGrimoire.Interp.AddressBook.plainTy 4981708834602417186

MojoGrimoire.Interp.AddressBook.pathTo 7836785904161527113

MojoGrimoire.Interp.AddressBook.nicheStart 10921477982487150814

MojoGrimoire.Interp.AddressBook.numbersIn 3692739099256560093

MojoGrimoire.Interp.AddressBook.partsOf 17547368767741375554

MojoGrimoire.Interp.AddressBook.window 345750267940093249

MojoGrimoire.Interp.Value.bufferPath 13845609513467693305

MojoGrimoire.Interp.Value.mayHoldList 12691053587459328428

MojoGrimoire.Interp.firstAddress 16857131331696400500

MojoGrimoire.Interp.AddressBook.within 17725377264960383576

MojoGrimoire.Interp.AddressBook.addAt 3184232840680824092

MojoGrimoire.Interp.Clearing 3679103545506041618
```
