import VersoManual
import MojoGrimoire.Interp.ForeignMemory
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "C functions on memory: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Interp.ForeignResult MojoGrimoire.Interp.wordBytes MojoGrimoire.Interp.readWord MojoGrimoire.Interp.writeWords MojoGrimoire.Interp.longestText
*Definition: words in memory.* A word is 8 bytes, the lowest first.
:::

:::readable MojoGrimoire.Interp.hide MojoGrimoire.Interp.hidden?
*Definition: what C keeps for a program.* A whole number of GMP and the result
of a thread are not in the memory that a program can read. The program has a
word that leads to them, and must not use it for anything else.
:::

:::readable MojoGrimoire.Interp.bigNumber MojoGrimoire.Interp.readBig MojoGrimoire.Interp.runBig
*Definition: the functions of GMP.* A number of GMP is a record of 16 bytes at
an address that the program chooses.

- `__gmpz_init` makes a record of the number 0, and `__gmpz_clear` gives it up.
  A record that is not made, or given up, is outside the subset.
- `__gmpz_import` sets a number to the words at an address, and `__gmpz_export`
  writes its words to an address. The latter stores how many words it wrote,
  unless the address for that is 0.
- `__gmpz_size` gives the number of 64-bit words, and `__gmpz_sizeinbase` the
  number of digits of a base.
- `__gmpz_mul`, `__gmpz_gcd`, `__gmpz_tdiv_q`, `__gmpz_tdiv_r`, `__gmpz_pow_ui`
  and `__gmpz_ui_pow_ui` set the first number to a result of the other two. All
  may be the same record.

A division by 0 ends a program with a signal, so it is outside the subset.
:::

:::readable MojoGrimoire.Interp.openPath MojoGrimoire.Interp.readDescriptor
*Definition: files for C.* `open` opens a file to be read and gives its
descriptor. The path ends at the first zero byte. `read` copies bytes from the
position of an open file to an address, and gives how many: none at the end.
Both give -1 when they fail. To open a file for more than reading is outside
the subset.
:::

:::readable MojoGrimoire.Interp.startDate MojoGrimoire.Interp.readTime MojoGrimoire.Interp.sleepFor MojoGrimoire.Interp.readUse
*Definition: time and use.* `clock_gettime` stores seconds and nanoseconds of
the clock of the run. The clock of the date is ahead of it by a fixed time.
`nanosleep` moves the clock on by the time that is asked for. `getrusage` stores
the time on the clock as the time used, how much memory has an address as
the most memory used, and 0 for all else. A program may find other numbers on a
machine.
:::

:::readable MojoGrimoire.Interp.joinThread
*Definition: the end of a thread.* `pthread_join` waits for a thread. A thread
runs to its end when it is made, so there is nothing to wait for. The function
stores what the thread gave, unless the address for it is 0. A second wait for
one thread is outside the subset.
:::

:::readable MojoGrimoire.Interp.memoryFunctions MojoGrimoire.Interp.runOnMemory
*Definition: the table.* The table says what each of these functions takes.
`strtoull` stores the address where the number ends, unless the address for it
is 0. `malloc_trim` finds no memory to give back. The functions for the
attributes of a thread accept every stack of 16,384 bytes or more, and give 22
for a smaller one. A smaller stack changes nothing that a program can see.
:::

```pins
MojoGrimoire.Interp.ForeignResult 7293169697927459237

MojoGrimoire.Interp.wordBytes 13315280275039829014

MojoGrimoire.Interp.readWord 582256339294235669

MojoGrimoire.Interp.writeWords 15129566618560798423

MojoGrimoire.Interp.longestText 18195328430699514299

MojoGrimoire.Interp.hide 17854645004356939554

MojoGrimoire.Interp.hidden? 11986062911850768743

MojoGrimoire.Interp.bigNumber 12962617573508907952

MojoGrimoire.Interp.readBig 17707895147620200627

MojoGrimoire.Interp.runBig 11116690558107354272

MojoGrimoire.Interp.openPath 3142329453060898116

MojoGrimoire.Interp.readDescriptor 15117673079102384865

MojoGrimoire.Interp.startDate 16608006344594302730

MojoGrimoire.Interp.readTime 3430343360782500175

MojoGrimoire.Interp.sleepFor 3069772157024007685

MojoGrimoire.Interp.readUse 6898174416430314633

MojoGrimoire.Interp.joinThread 8878514997309733328

MojoGrimoire.Interp.memoryFunctions 13835698710974338334

MojoGrimoire.Interp.runOnMemory 1771222057183786253
```
