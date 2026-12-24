import VersoManual
import MojoGrimoire.Comptime.Reached
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What a run reaches: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.readTask MojoGrimoire.Comptime.drain MojoGrimoire.Comptime.mayCall MojoGrimoire.Comptime.Slot.mayRun MojoGrimoire.Comptime.drainFor
*Definition: the order of expansion.* The bodies that wait are read one by
one until none is left. A constant that calls a function needs its body, and
the bodies that this may run, before the others.
:::

```pins
MojoGrimoire.Comptime.readTask 1128513138131600846

MojoGrimoire.Comptime.drain 5596963616545546507

MojoGrimoire.Comptime.mayCall 2684821139519972312

MojoGrimoire.Comptime.Slot.mayRun 3863575423728255131

MojoGrimoire.Comptime.drainFor 13548279519738447845
```
