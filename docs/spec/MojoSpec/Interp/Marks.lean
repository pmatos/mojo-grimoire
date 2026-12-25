import VersoManual
import MojoGrimoire.Interp.Marks
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Marks and jumps: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Interp.setMark MojoGrimoire.Interp.jumpTo
*Rule: marks and jumps.* A mark that is set in a buffer gives 0. A jump to the
buffer gives nothing back: the run goes on where the mark was set, which then gives
1. This can happen any number of times. Memory stays as the jump finds it, and no
value ends because of the jump.
:::

:::readable MojoGrimoire.Interp.frameAddress MojoGrimoire.Interp.stackAddress MojoGrimoire.Interp.runOnMarks
*Rule: the addresses of the frame and of the stack.* The program writes them to the
first and the third word of the buffer, and a jump needs them there. Their
values say nothing else: here each function has the same two. A jump to a buffer without
them, and the frame of a caller, are outside the subset.
:::

A program whose function reads, after a jump, a variable that changed since the mark
has no single result, and neither has one that jumps to a mark whose function has
returned. The model gives the first the changed value, and does not notice the second.

```pins

MojoGrimoire.Interp.setMark 4514732314398339559

MojoGrimoire.Interp.jumpTo 7558150240133685060

MojoGrimoire.Interp.frameAddress 3733650631213539902

MojoGrimoire.Interp.stackAddress 9247546210274048225

MojoGrimoire.Interp.runOnMarks 12036764783747932461
```
