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
that `fopen` opened, the place where `strtok` goes on, the numbers of `rand`,
where the texts and the functions of the program are that C can get, the variables
whose text lies in memory, and the functions to call at the end. An open file remembers
whether a read came to its end or failed.
:::

:::readable MojoGrimoire.Core.outputKept
*Definition: the size of the buffer.* C keeps up to 4096 bytes of output when the
standard output is no terminal.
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

MojoGrimoire.Core.ForeignState 3166843460185929827

MojoGrimoire.Core.outputKept 12387291940916844137

MojoGrimoire.Core.randomFrom 2588886778019856608

MojoGrimoire.Core.nextRandom 15171383997332201447
```
