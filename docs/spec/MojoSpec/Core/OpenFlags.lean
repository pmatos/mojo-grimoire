import VersoManual
import MojoGrimoire.Core.OpenFlags
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The flags of `open`: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.openModeOfFlags
*Definition: the flags.* The lowest two bits say whether the file is read (0),
written (1) or both (2). Each other flag is one bit:

- 0x40 makes the file when it is missing, and with 0x80 a file that is there
  already is an error;
- 0x200 drops what the file holds, and 0x400 writes at its end;
- 0x10000 opens only a directory;
- 0x20000 makes a link at the end of the path an error;
- 0x80000 keeps the descriptor from another program that takes the place of this one;
- 0x200000 gives a descriptor of the name alone, by which nothing can be read or
  written.

A file with no name (0x400000) and one that is read past the memory of the system
(0x4000) depend on the disk, and are outside the subset. Any other flag changes
nothing that a program can find out.
:::

```pins

MojoGrimoire.Core.openModeOfFlags 13329232170168960628
```
