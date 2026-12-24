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
file. A program may only read the bytes of a file. No variable shares a page
with it.
:::

:::readable MojoGrimoire.Interp.entriesIn MojoGrimoire.Interp.isReserved
*Definition: what lies in a range of addresses.* A range is reserved when all
of its bytes lie in memory that the program asked the system for at one time, and
none of them was given back. A request about the memory of a variable is outside
the subset.
:::

:::readable MojoGrimoire.Interp.release
*Rule: giving memory back.* A program gives back whole pages, all that it asked
for or some of them. No later use of their addresses finds a value.
:::

:::readable MojoGrimoire.Interp.clear
*Rule: clearing memory.* Pages that are not needed for now are zero again when
the program next reads them. Pages with the bytes of a file have those bytes
again.
:::

```pins
MojoGrimoire.Interp.pageSize 17176013104265050723

MojoGrimoire.Interp.pageEnd 13109385641193522317

MojoGrimoire.Interp.reserve 7062697148404929260

MojoGrimoire.Interp.entriesIn 9188881972161741491

MojoGrimoire.Interp.isReserved 13626177177114291525

MojoGrimoire.Interp.release 15716114012419464776

MojoGrimoire.Interp.clear 2812845615546823893
```
