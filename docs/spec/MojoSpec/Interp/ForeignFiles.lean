import VersoManual
import MojoGrimoire.Interp.ForeignFiles
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "C functions on files and the system: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Interp.settled MojoGrimoire.Interp.pathAt MojoGrimoire.Interp.openStream MojoGrimoire.Interp.openStream.onSystem MojoGrimoire.Interp.streamAt MojoGrimoire.Interp.changeStream
*Definition: open files of C.* `fopen` opens a file and gives an address that
stands for it, or 0 when it cannot. `fclose` closes it. A use of the address after
that is outside the subset.
:::

:::readable MojoGrimoire.Interp.readStream MojoGrimoire.Interp.readLineTo MojoGrimoire.Interp.seekStream MojoGrimoire.Interp.writeStream
*Rule: reading and writing.* A read of a file goes on where the last one stopped.
One that finds fewer bytes than it asks for notes that the file has ended, which
`feof` tells. `fgets` reads a line with its end, or as much as there is room for. `fseek` moves the position, and the file has not ended any
more. What a program writes to a file is in the file at once, where C has a
buffer. A program can tell only when it reads the file in another way before
it closes it.
:::

:::readable MojoGrimoire.Interp.fileFunctions MojoGrimoire.Interp.runOnFiles
*Definition: the functions on files.* `fread` and `fwrite` give how many whole
elements they moved. `unlink`, `rmdir`, `remove` and `mkdir` change directories, and
`access` says whether a path leads to something. A test whether a file may be run is outside the subset.
:::

:::readable MojoGrimoire.Interp.newText MojoGrimoire.Interp.libraryFunctions MojoGrimoire.Interp.processNumber MojoGrimoire.Interp.runInLibrary
*Definition: the rest of the C library.*

- `strdup` and `strndup` copy a text to a new block, and `strerror` gives the
  message of an error.
- `getenv`, `setenv`, `unsetenv` and `putenv` read and change the variables of the
  environment.
- `rand` and `random` give the next random number, and `srand` starts them anew.
- `time` and `gettimeofday` give the date, and `sleep` waits.
- `sched_yield` ends the turn of the thread.
- A lock of `pthread_mutex_lock` that is taken already would never be free in a
  program with one thread, so waiting for it is outside the subset. So is every
  use of a lock, and `pthread_self`, while there are several threads.
- `getpid`, `getuid`, `gethostname` and their like tell about the machine. A
  program may find other answers on another machine.
:::

```pins
MojoGrimoire.Interp.settled 11537261285214357987

MojoGrimoire.Interp.pathAt 12083706413251977501

MojoGrimoire.Interp.openStream 17987176123938583708

MojoGrimoire.Interp.openStream.onSystem 13157217234489425892

MojoGrimoire.Interp.streamAt 12352961022342128081

MojoGrimoire.Interp.changeStream 13348799802807577910

MojoGrimoire.Interp.readStream 13214893246528466480

MojoGrimoire.Interp.readLineTo 14382508949390267990

MojoGrimoire.Interp.seekStream 18058163850158220007

MojoGrimoire.Interp.writeStream 13468744713774072105

MojoGrimoire.Interp.fileFunctions 8212576178319958180

MojoGrimoire.Interp.runOnFiles 3164034514334436697

MojoGrimoire.Interp.newText 10294912625466497122

MojoGrimoire.Interp.libraryFunctions 230681329877836889

MojoGrimoire.Interp.processNumber 10798561863450631581

MojoGrimoire.Interp.runInLibrary 1434412796647384215
```
