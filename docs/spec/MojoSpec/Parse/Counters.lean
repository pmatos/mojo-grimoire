import VersoManual
import MojoGrimoire.Parse.Counters
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Making counters" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.counterOf MojoGrimoire.Parse.counterCall?
*Rule: the keys of a counter.* `Counter[K](a, b, …)` counts its arguments, each once it is
a $`K`, and `Counter[K](xs)` the elements of a list. Without `[K]` the first argument gives the type
of the keys: its own, or that of its elements if it is the only argument and a list.
:::

:::readable MojoGrimoire.Parse.libraryCreation?
*Definition: what a call of such a type makes.* `T(a, b, …)` is read by the rule of static tuples,
of counters, or of deques and linked lists, whichever $`T` is.
:::

```pins

MojoGrimoire.Parse.counterOf 3927978555647578439

MojoGrimoire.Parse.counterCall? 1696022122461739113

MojoGrimoire.Parse.libraryCreation? 16037588482958615944
```
