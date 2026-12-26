import VersoManual
import MojoGrimoire.Comptime.PlainResults
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Results that are copies: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.plainlyCalled
*Rule: a function given for one that returns no reference.* A function that returns `ref[s.n] Int` may stand for a
parameter in brackets of the type `def(ref s: S) thin -> Int`. A call of the parameter gives a copy of what the
reference refers to, which is made before the arguments die.
:::

```pins
MojoGrimoire.Comptime.plainlyCalled 3001632726774063642
```
