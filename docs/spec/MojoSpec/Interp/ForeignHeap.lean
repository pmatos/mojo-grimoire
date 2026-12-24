import VersoManual
import MojoGrimoire.Interp.ForeignHeap
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Memory of C: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Interp.memoryError MojoGrimoire.Interp.mostMemory MojoGrimoire.Interp.newBlock
*Definition: a new block.* `malloc` gives a block of memory, whose address is a
multiple of 16. The block holds no value until the program writes one, and a read
before that is an error of the program, which stops the run. `calloc` gives a block of zeros. A request that no
machine can meet gives the address 0. How much memory there is depends on the
machine, so a request for very much memory is outside the subset.
:::

:::readable MojoGrimoire.Interp.blockAt MojoGrimoire.Interp.freeBlock
*Rule: giving a block back.* `free` takes the address of a block that is not given
back yet, or 0, which does nothing. A use of the block after that stops the run.
What happens with any other address is not defined, so it is outside the subset.
:::

:::readable MojoGrimoire.Interp.resizeBlock
*Rule: another size.* `realloc` makes a new block with the values of the old one, as many as fit,
and gives the old one back. With the address 0 it is `malloc`. With the size 0 it
is `free`, and gives 0. A size that cuts a value in two is outside the subset. A
machine may leave the block where it is, which a program must not rely on.
:::

:::readable MojoGrimoire.Interp.heapFunctions MojoGrimoire.Interp.runOnHeap
*Definition: the functions.* `aligned_alloc` and `posix_memalign` also say of which
power of two the address must be a multiple. `posix_memalign` stores the address
and gives the number of an error, or 0.
:::

```pins
MojoGrimoire.Interp.memoryError 1991736333165193980

MojoGrimoire.Interp.mostMemory 1052954014054709255

MojoGrimoire.Interp.newBlock 8491587315634345696

MojoGrimoire.Interp.blockAt 7159934801271859596

MojoGrimoire.Interp.freeBlock 2784997349861518852

MojoGrimoire.Interp.resizeBlock 1432713828087047412

MojoGrimoire.Interp.heapFunctions 2424691262150787913

MojoGrimoire.Interp.runOnHeap 18029405864953513891
```
