import VersoManual
import MojoGrimoire.Interp.ForeignResult
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Results and errors of C functions: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Interp.ForeignResult MojoGrimoire.Interp.given
*Definition: the result of a C function.* A C function gives numbers of the types
that C declares. What the program takes of them is said by the type that it asks
for.
:::

:::readable MojoGrimoire.Interp.foreignState MojoGrimoire.Interp.changeForeign MojoGrimoire.Interp.noteError MojoGrimoire.Interp.settle
*Definition: the number of the last error.* Most functions of C that fail give
-1 or 0 and note why, as the number of an error: where the system gives the
negative of that number, the function gives -1. A call that does not fail leaves
the number as it is. Code that runs at compile time has no such number, so a
function that needs it is outside the subset there.
:::

:::readable MojoGrimoire.Interp.textAt MojoGrimoire.Interp.textUpTo MojoGrimoire.Interp.putText MojoGrimoire.Interp.programText
*Definition: texts in memory.* A text for C is the bytes from an address up to the
first zero byte. Some functions read at most a given number of bytes, and
then no zero byte is needed. The program itself has only texts in UTF-8, so other
bytes that would become one are outside the subset.
:::

```pins
MojoGrimoire.Interp.settle 4938344447204379394

MojoGrimoire.Interp.ForeignResult 5672313183633795105

MojoGrimoire.Interp.given 1649792244239546436

MojoGrimoire.Interp.foreignState 16127546838278984621

MojoGrimoire.Interp.changeForeign 7786577287828188705

MojoGrimoire.Interp.noteError 2740200039428010893

MojoGrimoire.Interp.textAt 16795692145131892575

MojoGrimoire.Interp.textUpTo 1790203814053076204

MojoGrimoire.Interp.putText 5354633994393826830

MojoGrimoire.Interp.programText 11963223479754002291
```
