import VersoManual
import MojoGrimoire.Interp.AtEnd
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The end of a program: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Interp.unhandledText MojoGrimoire.Interp.reported MojoGrimoire.Interp.reported_none
*Rule: an error that leaves `main`.* It ends the program, which first writes two lines to the number 2, the second of
which has the text of the error. When a program gives the number 2 to a file or to a copy of its standard output, the lines go there, before
all that the end of the program still writes. When the number is closed, they are lost.

What a failed check writes, such as that of an index, names a place in memory. When it does not go to the standard
error output, the program is outside the subset. This holds for a check in a function for the end too.
:::

:::readable MojoGrimoire.Interp.endsInOrder MojoGrimoire.Interp.finishRun
*Rule: functions for the end.* A program can give functions to C's `atexit`. They
are called after `main`, the last one first, whether `main` returns, raises or
calls `exit`. A function given twice is called twice. One of them may give another,
which is then the next. An `exit` in one of them sets the code of the program, and the
rest are still called. A run that ends in any other way calls none.
:::

:::readable MojoGrimoire.Interp.finishRun_none
*Lemma.* When no function is left for the end, the run ends as `main` did.
:::

```pins
MojoGrimoire.Interp.unhandledText 7106690932929251966

MojoGrimoire.Interp.reported 10859793287155417579

MojoGrimoire.Interp.reported_none 17558738626882434436

MojoGrimoire.Interp.endsInOrder 8596965071820244840

MojoGrimoire.Interp.finishRun 3320942999948551817

MojoGrimoire.Interp.finishRun_none 11419340117398365115
```
