import VersoManual
import MojoGrimoire.Interp.Reserved
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Memory from the system: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Interp.pageSize MojoGrimoire.Interp.pageEnd MojoGrimoire.Interp.reserve
*Definition: reserved memory.* Memory from the system comes in pages of 4096
bytes and starts at a multiple of that size. Its bytes are zero, or those of a
file. A program may only read the bytes of a file, unless they are its own copy. No variable shares a page
with it. The memory is at the address that the program chose, if there is one.
:::

:::readable MojoGrimoire.Interp.freeParts MojoGrimoire.Interp.unusedParts MojoGrimoire.Interp.isReserved
*Definition: what lies in a range of addresses.* A range is reserved when all
of its bytes lie in memory that the program asked the system for, at once or in
pieces side by side, and none of them was given back. A request about the memory of a variable is outside
the subset.
:::

:::readable MojoGrimoire.Interp.release
*Rule: giving memory back.* A program gives back whole pages, all that it asked
for or some of them. No later use of their addresses finds a value.
:::

:::readable MojoGrimoire.Interp.zeroNumbers MojoGrimoire.Interp.zeroBytes MojoGrimoire.Interp.clear
*Rule: clearing memory.* Pages that are not needed for now are zero again when
the program next reads them, but shared memory keeps what it holds. Pages with the bytes
of a file have those bytes again. When the program could write there, reading them
again is outside the subset. A value that lies across the end of the cleared pages loses only the bytes in
them, which is outside the subset when it does not consist of numbers and `Bool` values.
:::

```pins
MojoGrimoire.Interp.pageSize 17176013104265050723

MojoGrimoire.Interp.pageEnd 13109385641193522317

MojoGrimoire.Interp.reserve 10123304048665179427

MojoGrimoire.Interp.isReserved 13460473187584243524

MojoGrimoire.Interp.release 2349688021664889310

MojoGrimoire.Interp.clear 8926356357442690895

MojoGrimoire.Interp.freeParts 14367454194650507852

MojoGrimoire.Interp.unusedParts 11106759906564154349

MojoGrimoire.Interp.zeroNumbers 5778223372069203574

MojoGrimoire.Interp.zeroBytes 1646562760498594589
```
