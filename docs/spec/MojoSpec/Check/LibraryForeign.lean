import VersoManual
import MojoGrimoire.Check.LibraryForeign
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "C functions that the library calls: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.terminalCall MojoGrimoire.Check.sendingCall MojoGrimoire.Check.writingCalls MojoGrimoire.Check.refusalCalls MojoGrimoire.Check.libraryCalls
*Table: the calls in the library.* Each function of the library that works on
files, directories, the variables of the surroundings or time calls functions of
C. Most of them can end in an error, so they also call what `print` calls
(`writingCalls`), and those on files and directories call `strerror`
(`refusalCalls`). To write to a file descriptor or to an output of the program calls `write` alone. `RawFileDescriptor(n)`, which checks `n`, and `isatty(n)` also call what `print` calls. To make a pipe, it calls `pipe`, and `fcntl` with two fixed arguments. To read a file, for example, the library calls `read` with a
number of 32 bits, an address and a number of 64 bits, and takes a number of 64
bits. To open a library it calls `dlopen` and `dlerror`, to find a name in one `dlsym`, and to close one
`dlclose`. The rules for the calls that a program makes itself hold for these too, so a
program that reads a file and calls `read` with other kinds is not valid.
:::

```pins
MojoGrimoire.Check.terminalCall 10552540299498392284

MojoGrimoire.Check.sendingCall 11823122624623577509

MojoGrimoire.Check.writingCalls 531551706665570780

MojoGrimoire.Check.refusalCalls 3320017768031102187

MojoGrimoire.Check.libraryCalls 2864229446730231605
```
