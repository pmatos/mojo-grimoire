import VersoManual
import MojoGrimoire.Interp.Foreign
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What C functions do: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Interp.foreignNumbers MojoGrimoire.Interp.foreignInt
*Definition: what a C function gets.* A C function gets the numbers that its
arguments hold, one after the other, and for a pointer its address. It takes the low bits of a number that is
wider than what it declares. A narrower number has upper bits that nothing
defines, so such a call is outside the subset.
:::

:::readable MojoGrimoire.Interp.foreignResult
*Definition: what a program gets.* A program takes the low bits of a result
that is wider than the type it asks for, and for `Bool` the lowest bit. A
struct or a tuple takes one result for each number in it. A pointer takes an
address, and an `Optional` of a pointer holds nothing when that is 0.
:::

:::readable MojoGrimoire.Interp.magnitude MojoGrimoire.Interp.shiftLetter
*Definition: the parts of the C functions.* The magnitude of the lowest number
of a type is that number itself, since the type has no other. The letters that
change case are those of ASCII, and every other byte stays as it is.
:::

:::readable MojoGrimoire.Interp.runSystemCall
*Rule: a call of the system.* The low 32 bits of `rax` are the number of the
call. The system reads the low bits of an argument that is wider than what it
expects. A call that leaves out a register that the system reads, or passes less
than it reads there, is outside this semantics.
:::

:::readable MojoGrimoire.Interp.foreignTables MojoGrimoire.Interp.runForeign
*Definition: the C functions.*

- `abs`, `labs` and `llabs` give the magnitude of a number.
- `toupper` and `tolower` change the case of a letter.
- `ldiv` and `lldiv` give a quotient, rounded towards zero, and its remainder.
  A division by zero is outside the subset.
- `isalpha` and its like test a character.
- `usleep` does nothing that a program can see.
- `close` closes an open file, and `lseek` moves its position from the start,
  from where it is, or from the end, and gives the new one.
- `mmap`, `munmap` and `madvise` reserve memory, give it back and clear it.

The last five call the system, and give -1 for each of its errors, whose number
they note.

Those that work on memory, texts, files and floating-point numbers follow in
the next sections. Any other C
function is outside the subset, and so is a call with fewer
arguments than the function takes. Further arguments change nothing.
:::

:::readable MojoGrimoire.Interp.startThread
*Definition: a new thread.* `pthread_create` gets a function of the program and
one word for it. In the model the thread runs to its end at once, before
`pthread_create` gives 0. That is one of the orders in which a machine may run a
program with threads, and the only one when each thread is waited for
before anything else happens. The function takes the word as its parameter,
which may be a pointer. Its result is kept for `pthread_join`.
:::

:::readable MojoGrimoire.Interp.foreignDepth MojoGrimoire.Interp.callForeign
*Rule: calling a C function.* A call reads its arguments, runs the function on
their numbers and makes a value of the type of the result. Only
`pthread_create`, `qsort` and `bsearch` can take a function of the program.
No C function runs at compile time: the call fails.
:::

:::readable MojoGrimoire.Interp.elementsAt MojoGrimoire.Interp.orderElements
*Rule: comparing for C.* `qsort` and `bsearch` get a function of the program that
takes two addresses and gives an `Int32`: below 0 when the first element comes
first, and above 0 when it comes last.
:::

```pins
MojoGrimoire.Interp.runForeign 11323395565426403279

MojoGrimoire.Interp.shiftLetter 7561470145507936239

MojoGrimoire.Interp.magnitude 15853143105615852306

MojoGrimoire.Interp.foreignResult 5464579811781969642

MojoGrimoire.Interp.foreignInt 7843030707880239408

MojoGrimoire.Interp.foreignNumbers 2152679686039833885

MojoGrimoire.Interp.callForeign 12222383947956828736

MojoGrimoire.Interp.foreignDepth 14262368236175305799

MojoGrimoire.Interp.runSystemCall 10549184179454694260

MojoGrimoire.Interp.foreignTables 11239574885607927318

MojoGrimoire.Interp.startThread 14149201887793344579

MojoGrimoire.Interp.elementsAt 7663484177179852519

MojoGrimoire.Interp.orderElements 10681889234957323915
```
