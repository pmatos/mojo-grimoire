import VersoManual
import MojoGrimoire.Interp.ForeignTextCalls
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What texts for C do: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Interp.foreignTextBytes MojoGrimoire.Interp.foreignTextResult
*Rule: operations on a text for C.* A text for C is a pointer, and each use reads
its bytes anew. So a program that changes them sees the change. `len` counts the
bytes before the zero byte, and two texts are equal when these bytes are. `print`
writes them, and `repr` writes the bytes as numbers with the zero byte.

A literal has one place in memory, however often the program uses it, and stays
there. `get_errno` gives the number of the last error of C, and `set_errno`
changes it.
:::

```pins
MojoGrimoire.Interp.foreignTextBytes 15934975773709588299

MojoGrimoire.Interp.foreignTextResult 16063125484960613642
```
