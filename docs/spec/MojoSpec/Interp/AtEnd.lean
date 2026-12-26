import VersoManual
import MojoGrimoire.Interp.AtEnd
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The end of a program: readable blocks" =>

:::moduleDocs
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

MojoGrimoire.Interp.endsInOrder 8596965071820244840

MojoGrimoire.Interp.finishRun 11466590660345999450

MojoGrimoire.Interp.finishRun_none 11419340117398365115
```
