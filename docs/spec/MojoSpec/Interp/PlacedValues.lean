import VersoManual
import MojoGrimoire.Interp.PlacedValues
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Values put into raw memory: readable blocks" =>

:::moduleDocs
:::

A program may use the bytes of a list or an array, or memory from the system, as the place of a value:

```
var room = Array[UInt64, 8](fill=0)
var p = Pointer(to=room).unsafe_bitcast[List[Int]]()
p.unsafe_write([1, 2, 3])
```

:::readable MojoGrimoire.Interp.withGap MojoGrimoire.Interp.AddressBook.placed MojoGrimoire.Interp.AddressBook.holdsPlaced
*Definition: a value in the memory of another.* The value that `unsafe_write` puts there has an entry
of its own in the address book, for the addresses that it takes up. The memory around it keeps
the other addresses. The value does not die with the memory that it lies in: the program
ends it, for example by `unsafe_deinit_pointee`.
:::

:::readable MojoGrimoire.Interp.AddressBook.bytesUnder MojoGrimoire.Interp.AddressBook.withoutBytes MojoGrimoire.Interp.AddressBook.lacksBytes
*Limit: the bytes of such a value.* To read or to write single bytes of a value that is not made of numbers alone is
outside the subset. So is a use of the value after a write to its bytes.
:::

```pins

MojoGrimoire.Interp.withGap 10677463315570021305

MojoGrimoire.Interp.AddressBook.placed 13578515566260445253

MojoGrimoire.Interp.AddressBook.holdsPlaced 10606280345680728533

MojoGrimoire.Interp.AddressBook.bytesUnder 253190219181172567

MojoGrimoire.Interp.AddressBook.withoutBytes 16661218402388017315

MojoGrimoire.Interp.AddressBook.lacksBytes 6122321008363841214
```
