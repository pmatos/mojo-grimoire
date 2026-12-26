import VersoManual
import MojoGrimoire.Parse.Counters
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Making counters" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.counterKey?
*Definition: the keys of a counter.* They have the type that the first field of its pairs has.
:::

:::readable MojoGrimoire.Parse.counterOf MojoGrimoire.Parse.counterCall? MojoGrimoire.Parse.iteratedList?
*Rule: the keys of a counter.* `Counter[K](a, b, …)` counts its arguments, each once it is
a $`K`, and `Counter[K](xs)` what a loop over `xs` gives: the elements of a list, an array, a set, a
deque, a linked list or a range, and the keys of a dictionary or a counter. Without `[K]` the
first argument gives the type of the keys: its own, or that of its elements if it is the only
argument and has some.
:::

:::readable MojoGrimoire.Parse.libraryCreation?
*Definition: what a call of such a type makes.* `T(a, b, …)` is read by the rule of static tuples,
of counters, of deques and linked lists, or of sets of small numbers, whichever $`T` is.
:::

```pins
MojoGrimoire.Parse.counterOf 3724534287874584735

MojoGrimoire.Parse.counterCall? 5153340807114654847

MojoGrimoire.Parse.libraryCreation? 171669023971947258

MojoGrimoire.Parse.iteratedList? 15379504905014166300

MojoGrimoire.Parse.counterKey? 769670091716018275
```
