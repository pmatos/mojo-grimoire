import VersoManual
import MojoGrimoire.Check.InputCalls
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Signatures of the calls on files, input and arguments" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.inputSig
*Definition: the hidden functions on the surroundings.* They open, read, write,
move in, copy, close and remove a file, make a pipe, enter the directory of a descriptor, ask for a terminal, make, list and remove directories, say what a
path leads to and what is known of it, give the parts of a path, make links and
further names, change the working directory, choose the name of a temporary file,
read a line of standard input, give the arguments of the program, and find the number
and the parts in the text of an error. They open and close libraries, and find names in them. They also
draw random numbers. One more stands for what has no meaning here. A file is
given by its descriptor. No program can name them: `open`, `input`, `argv` and
the types `FileHandle`, `Path` and `OwnedDLHandle` are written with them.
:::

```pins
MojoGrimoire.Check.inputSig 9412557105774099805
```
