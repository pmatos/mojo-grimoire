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

:::readable MojoGrimoire.Interp.currentDirectory MojoGrimoire.Interp.onDescriptor MojoGrimoire.Interp.openAt MojoGrimoire.Interp.closeDescriptor MojoGrimoire.Interp.readDescriptor MojoGrimoire.Interp.seekIn MojoGrimoire.Interp.writeOutput MojoGrimoire.Interp.writeDescriptor MojoGrimoire.Interp.makePipe
*Rule: files.*

- `openat` opens a file as its flags say and gives its descriptor. The path ends at
  the first zero byte. It leads from the directory with the descriptor given, or
  from the one where the program runs, whose number is -100. A path that starts with
  `/` does not use that directory. The rights that a new file gets must let its
  owner read and write it. Without them the call is outside this semantics.
- `read` copies bytes from the position of an open file to an address, and gives
  how many: none at the end.
- `lseek` moves the position from the start, from where it is, or from the end,
  and gives the new one.
- `write` copies bytes from an address to an open file, and gives how many. What goes
  to the standard output comes out at once, and must be UTF-8.
- `pipe` makes a pipe and stores its two descriptors: the bytes that are written to
  the second can be read from the first, in the same order, once.
- `close` closes the file.

A write to a pipe that nobody can read ends the program.
A descriptor that is not open is the error -9, and so is one that is not open for what is asked. Moving in the
standard output or the standard error output is outside this semantics.
:::

:::readable MojoGrimoire.Interp.onlyFlags MojoGrimoire.Interp.placeFor MojoGrimoire.Interp.fixedPlace MojoGrimoire.Interp.mapMemory MojoGrimoire.Interp.unmapMemory MojoGrimoire.Interp.adviseMemory
*Rule: memory from the system.*

- `mmap` gives new memory and its address, or an error for a length or an offset
  that it does not take. With the flag 0x20 the memory is zero. Without it, it
  holds the bytes of an open file from the offset on. The length is rounded up to
  whole pages.
- A program may ask for an address. The memory is there when all of its pages
  are free, and else at another address. With the flag 0x100000 the call fails
  instead: with -17 for pages in use. With the flag 0x10 the memory is at that address
  in any case, and takes the place of what was there.
- The memory of a file is either the program's own (the flag 2), and what the program
  writes there does not change the file, or shared with the file (the flag 1). The file
  must be open to be read, and else the call gives -13. Memory that is shared and can be
  written needs a file that can be written too. What a program writes there would go to
  the file, which is outside this semantics, and so is a change of a file that is in
  memory.
- `munmap` gives back the pages of a range.
- `madvise` with the advice 4 clears the pages of a range, but not those of shared
  memory, which keep what they hold. The other pieces of
  advice that it takes change nothing that a program can see. It gives an error
  when a part of the range is not reserved, and clears the rest all the same.

How much memory there is depends on the machine, so a request for very much
memory is outside this semantics. So is memory that a program may not read, or whose
bytes it may run, and a file that is shorter than the range.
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

MojoGrimoire.Interp.onDescriptor 2354588939042337803

MojoGrimoire.Interp.openAt 5562461719918299437

MojoGrimoire.Interp.closeDescriptor 15383883615322854486

MojoGrimoire.Interp.readDescriptor 8655720168384026533

MojoGrimoire.Interp.seekIn 2599065056427218073

MojoGrimoire.Interp.onlyFlags 11983515254056655923

MojoGrimoire.Interp.placeFor 2690227140264116384

MojoGrimoire.Interp.mapMemory 10527371082245927141

MojoGrimoire.Interp.unmapMemory 4083146506354910564

MojoGrimoire.Interp.adviseMemory 6302586600663290945

MojoGrimoire.Interp.writeOutput 9961282551923289502

MojoGrimoire.Interp.writeDescriptor 277759112867137997

MojoGrimoire.Interp.makePipe 14523959774312673062

MojoGrimoire.Interp.fixedPlace 11698883503368252019
```
