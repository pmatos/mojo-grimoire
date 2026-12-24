import VersoManual
import MojoGrimoire.Core.ForeignState
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What the C library keeps: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.OpenStream MojoGrimoire.Core.ForeignState
*Definition: the state of the C library.* Between two calls the C library keeps
the number of the last error, the output that it has not written yet, the files
that `fopen` opened, the place where `strtok` goes on, the numbers of `rand`, and
where the texts of the program are that C can read. It also counts the sleeps of a
thread that runs. An open file remembers
whether a read came to its end or failed.
:::

:::readable MojoGrimoire.Core.outputKept
*Definition: the size of the buffer.* C keeps up to 4096 bytes of output when the
standard output is no terminal.
:::

:::readable MojoGrimoire.Core.threadSleeps
*Definition: the sleeps of a thread.* A new thread runs to its end before the
others go on. One that sleeps in a loop until another thread has done something
would never end, so a program is outside this semantics once a thread sleeps
more than 1000 times.
:::

:::readable MojoGrimoire.Core.randomFrom MojoGrimoire.Core.nextRandom
*Definition: random numbers.* `srand` makes 31 numbers of 32 bits from its
argument. Each next number is the sum of the one 3 places back and the one 31
places back, modulo 2^32, and `rand` gives it without its lowest bit. The first
310 are not used. A program that never calls `srand` gets the numbers of
`srand(1)`. C does not say how `rand` works. This is what a common library does,
so that the model gives the same numbers.
:::

```pins
MojoGrimoire.Core.OpenStream 2387757517693903543

MojoGrimoire.Core.ForeignState 11947622157046172750

MojoGrimoire.Core.outputKept 12387291940916844137

MojoGrimoire.Core.randomFrom 2588886778019856608

MojoGrimoire.Core.nextRandom 15171383997332201447

MojoGrimoire.Core.threadSleeps 9965900882900557942
```
