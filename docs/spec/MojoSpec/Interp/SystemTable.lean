import VersoManual
import MojoGrimoire.Interp.SystemTable
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The calls of the system by their numbers: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Interp.startDate MojoGrimoire.Interp.dateClocks MojoGrimoire.Interp.steadyClocks MojoGrimoire.Interp.programClock MojoGrimoire.Interp.readTime MojoGrimoire.Interp.readUse
*Rule: time and use.* `clock_gettime` stores seconds and nanoseconds of
the clock of the run. The clocks 0, 5 and 11 show the date, which is ahead of it by a
fixed time. The clocks 1 to 4, 6 and 7 all show the same, and so does the clock of
the program or of its thread, which has a number below 0. Any other number is no
clock, an error.

`getrusage` stores the time on the clock as the time used, how much memory has an
address as the most memory used, and 0 for all else. It takes 0 for the program, 1
for its thread, and -1 for the programs that it started, which are none. A program
may find other numbers on a machine.
:::

:::readable MojoGrimoire.Interp.ownPath MojoGrimoire.Interp.textsAt MojoGrimoire.Interp.startAgain MojoGrimoire.Interp.executePath
*Rule: running another program.* `execve` gives an error for a path that leads
nowhere, and for a file that is no program. No file of a run is one. The path
`/proc/self/exe` names the program itself, which then starts again.

It gets the arguments and the variables of two lists of addresses, each of which
ends with the address 0, and looks for libraries in the directories that the new `LD_LIBRARY_PATH` lists.
The files stay as they are, and what was printed stays
too. Nothing else is left of the first run: no value is destroyed, no function that
was left for the end is called, and output that C still held is lost. A program
that starts again with open files of its own or with several threads is outside the subset.
:::

:::readable MojoGrimoire.Interp.processNumber
*Definition: the number of the program.* The call `getpid` tells the number that the machine gave
the program. A program may find another one on another machine.
:::

:::readable MojoGrimoire.Interp.noSystemCall MojoGrimoire.Interp.systemCall
*Definition: the table.* Each call has a number. The table says what it reads
from the registers for arguments, and what it does. A number below 0 or from 500 on
is that of no call, and gives the error -38. So does 298, which asks for counts
that the machine of a run does not keep. Any other call is outside this semantics.
:::

```pins
MojoGrimoire.Interp.startDate 16608006344594302730

MojoGrimoire.Interp.dateClocks 17284114002981638477

MojoGrimoire.Interp.steadyClocks 4309270321354869847

MojoGrimoire.Interp.programClock 8846480762315343071

MojoGrimoire.Interp.readTime 15013885405034279124

MojoGrimoire.Interp.readUse 17636424293345244804

MojoGrimoire.Interp.ownPath 1779134878718337534

MojoGrimoire.Interp.textsAt 1284308709911165651

MojoGrimoire.Interp.startAgain 2300311178764979394

MojoGrimoire.Interp.executePath 7286150556214192963

MojoGrimoire.Interp.processNumber 10798561863450631581

MojoGrimoire.Interp.noSystemCall 16216946846177243003

MojoGrimoire.Interp.systemCall 1502442238623965792
```
