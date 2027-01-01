import VersoManual
import MojoGrimoire.Interp.Foreign
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What C functions do: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Interp.foreignInt
*Definition: what a C function takes.* A C function takes the low bits of a number that is
wider than what it declares. A narrower number has upper bits that nothing
defines, so such a call is outside the subset.
:::

:::readable MojoGrimoire.Interp.magnitude MojoGrimoire.Interp.shiftLetter
*Definition: the parts of the C functions.* The magnitude of the lowest number
of a type is that number itself, since the type has no other. The letters that
change case are those of ASCII, and every other byte stays as it is.
:::

:::readable MojoGrimoire.Interp.callSystem MojoGrimoire.Interp.runSystemCall
*Rule: a call of the system.* The low 32 bits of `rax` are the number of the
call. The system reads the low bits of an argument that is wider than what it
expects. A call that leaves out a register that the system reads, or passes less
than it reads there, is outside this semantics. Only the call that opens a file reads one
more, the rights to a new file, when it makes one.
:::

:::readable MojoGrimoire.Interp.foreignTables MojoGrimoire.Interp.runForeign
*Definition: the C functions.*

- `abs`, `labs` and `llabs` give the magnitude of a number.
- `toupper` and `tolower` change the case of a letter.
- `div`, `ldiv` and `lldiv` give a quotient, rounded towards zero, and its remainder.
  A division by zero is outside the subset.
- `isalpha` and its like test a character.
- `usleep` waits, as `sleep` does.
- `syscall` calls the system by a number, with the arguments that follow it.
- `open`, `openat` and `creat` open a file. The rights to a new file are one more
  argument of the first two.
- `close` closes an open file, and `lseek` moves its position from the start,
  from where it is, or from the end, and gives the new one.
- `dup`, `dup2` and `fcntl` copy a descriptor (the section on C functions on file descriptors).
- `mmap`, `munmap` and `madvise` reserve memory, give it back and clear it.

Those from `syscall` on call the system, and give -1 for each of its errors, whose number
they note.

Those that work on memory, texts, files, locks and floating-point numbers follow in
the next sections, and so do the instructions that set a mark and jump to it.
Any other C function is outside the subset, and so is a call with fewer
arguments than the function takes. Further arguments change nothing. Words and
floating-point numbers have registers of their own, so `labs(1.5, -5)` gives 5.
:::

:::readable MojoGrimoire.Interp.startThread MojoGrimoire.Interp.runThread
*Definition: a new thread.* `pthread_create` gets a function of the program and
one word for it. It makes a thread that calls the function, stores the number of
the thread and gives 0. The turn of the thread that made it ends there. The
function takes the word as its parameter, which may be a pointer. Its result is
kept for `pthread_join`.
:::

:::readable MojoGrimoire.Interp.callForeign
*Rule: calling a C function.* A call reads its arguments, runs the function on
their numbers and makes a value of the type of the result. Only
`pthread_create`, `atexit`, `qsort` and `bsearch` can call a function of the program. One
for `atexit` takes nothing and does not raise. A format cannot
have an argument that crosses in memory: such a call is outside the subset.
No C function runs at compile time: the call fails.
:::

:::readable MojoGrimoire.Interp.elementsAt MojoGrimoire.Interp.orderElements
*Rule: comparing for C.* `qsort` and `bsearch` get a function of the program that
takes two addresses and gives an `Int32`: below 0 when the first element comes
first, and above 0 when it comes last.
:::

```pins
MojoGrimoire.Interp.runForeign 9396803439874176904

MojoGrimoire.Interp.shiftLetter 7561470145507936239

MojoGrimoire.Interp.magnitude 15853143105615852306

MojoGrimoire.Interp.foreignInt 7843030707880239408

MojoGrimoire.Interp.callForeign 4908085014914498631

MojoGrimoire.Interp.runSystemCall 5263203178589838031

MojoGrimoire.Interp.foreignTables 9710185802061574700

MojoGrimoire.Interp.startThread 11295307136697396335

MojoGrimoire.Interp.elementsAt 7663484177179852519

MojoGrimoire.Interp.orderElements 7473134538069713513

MojoGrimoire.Interp.runThread 14043778200902528164

MojoGrimoire.Interp.callSystem 12442856067054120021
```
