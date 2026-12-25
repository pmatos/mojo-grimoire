import VersoManual
import MojoGrimoire.Interp.SystemCall
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What the system does: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Interp.wordBytes MojoGrimoire.Interp.readWord MojoGrimoire.Interp.writeWords MojoGrimoire.Interp.longestText
*Definition: words in memory.* A word is 8 bytes, the lowest first.
:::

:::readable MojoGrimoire.Interp.failing MojoGrimoire.Interp.badAddress MojoGrimoire.Interp.badArgument MojoGrimoire.Interp.lowestAddress MojoGrimoire.Interp.addressLimit
*Definition: errors.* Each error has a number, and a call that fails gives its
negative: -14 for an address that no program has, and -22 for an argument that
makes no sense. A program has the addresses from 65,536 on, up to the last page
before 2^47.
:::

:::readable MojoGrimoire.Interp.currentDirectory MojoGrimoire.Interp.onDescriptor MojoGrimoire.Interp.openAt MojoGrimoire.Interp.closeDescriptor MojoGrimoire.Interp.readDescriptor MojoGrimoire.Interp.seekIn
*Rule: files.*

- `openat` opens a file to be read and gives its descriptor. The path ends at
  the first zero byte. It leads from the directory where the program runs, whose
  number is -100. To open a file for more than reading is outside this
  semantics, and so is a path from another directory.
- `read` copies bytes from the position of an open file to an address, and gives
  how many: none at the end.
- `lseek` moves the position from the start, from where it is, or from the end,
  and gives the new one.
- `close` closes the file.

A descriptor that is not open is the error -9. What a program does with its
standard output in this way is outside this semantics.
:::

:::readable MojoGrimoire.Interp.onlyFlags MojoGrimoire.Interp.placeFor MojoGrimoire.Interp.mapMemory MojoGrimoire.Interp.unmapMemory MojoGrimoire.Interp.adviseMemory
*Rule: memory from the system.*

- `mmap` gives new memory and its address, or an error for a length or an offset
  that it does not take. With the flag 0x20 the memory is zero. Without it, it
  holds the bytes of an open file from the offset on. The length is rounded up to
  whole pages.
- A program may ask for an address. The memory is there when all of its pages
  are free, and else at another address. With the flag 0x100000 the call fails
  instead: with -17 for pages in use.
- `munmap` gives back the pages of a range.
- `madvise` with the advice 4 clears the pages of a range. The other pieces of
  advice that it takes change nothing that a program can see. It gives an error
  when a part of the range is not reserved, and clears the rest all the same.

How much memory there is depends on the machine, so a request for very much
memory is outside this semantics. So is memory that a program may not both read
and write, and a file that is shorter than the range.
:::

:::readable MojoGrimoire.Interp.startDate MojoGrimoire.Interp.readTime MojoGrimoire.Interp.readUse
*Rule: time and use.* `clock_gettime` stores seconds and nanoseconds of
the clock of the run. The clock of the date is ahead of it by a fixed time.
`getrusage` stores the time on the clock as the time used, how much memory has an
address as the most memory used, and 0 for all else. A program may find other
numbers on a machine.
:::

:::readable MojoGrimoire.Interp.executePath
*Rule: running another program.* `execve` gives an error for a path that leads
nowhere, and for a file that is no program. No file of a run is one. A program
that starts itself again is outside this semantics.
:::

:::readable MojoGrimoire.Interp.processNumber
*Definition: the number of the program.* The call `getpid` tells the number that the machine gave
the program. A program may find another one on another machine.
:::

:::readable MojoGrimoire.Interp.systemCall
*Definition: the table.* Each call has a number. The table says what it reads
from the registers for arguments, and what it does. Any other call is outside
this semantics.
:::

```pins

MojoGrimoire.Interp.wordBytes 13315280275039829014

MojoGrimoire.Interp.readWord 582256339294235669

MojoGrimoire.Interp.writeWords 15129566618560798423

MojoGrimoire.Interp.longestText 18195328430699514299

MojoGrimoire.Interp.failing 7926270424534213070

MojoGrimoire.Interp.badAddress 6151026785799569256

MojoGrimoire.Interp.badArgument 5618259463940684596

MojoGrimoire.Interp.lowestAddress 2351177225032293234

MojoGrimoire.Interp.addressLimit 11806024078715021874

MojoGrimoire.Interp.currentDirectory 10361895323156141584

MojoGrimoire.Interp.onDescriptor 3015244451570066306

MojoGrimoire.Interp.openAt 11452830874998715098

MojoGrimoire.Interp.closeDescriptor 15383883615322854486

MojoGrimoire.Interp.readDescriptor 8655720168384026533

MojoGrimoire.Interp.seekIn 2599065056427218073

MojoGrimoire.Interp.onlyFlags 11983515254056655923

MojoGrimoire.Interp.placeFor 2690227140264116384

MojoGrimoire.Interp.mapMemory 16708445762102594988

MojoGrimoire.Interp.unmapMemory 4083146506354910564

MojoGrimoire.Interp.adviseMemory 6302586600663290945

MojoGrimoire.Interp.startDate 16608006344594302730

MojoGrimoire.Interp.readTime 66767852601784556

MojoGrimoire.Interp.readUse 1826353452487826400

MojoGrimoire.Interp.executePath 9286245063126567489

MojoGrimoire.Interp.systemCall 16031747658110219366

MojoGrimoire.Interp.processNumber 10798561863450631581
```
