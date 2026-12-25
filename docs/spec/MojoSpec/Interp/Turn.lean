import VersoManual
import MojoGrimoire.Interp.Turn
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Where a turn ends: readable blocks" =>

:::moduleDocs
:::

Only one thread does its steps at a time. The others wait for their turn. A
turn ends before a step that other threads can notice, so what a thread does
between two such steps seems to happen at once. A program without data races
cannot tell the difference, since another thread sees the work of a thread only
after such a step.

:::readable MojoGrimoire.Interp.turn MojoGrimoire.Interp.await MojoGrimoire.Interp.waitFor
*Rule: the end of a turn.* A turn ends before each operation on an atomic value,
before a line of output and when a thread has been made. It also ends when a
thread waits for the end of another one, or for a time to pass. While there is
only one thread, no turn ends.
:::

```pins
MojoGrimoire.Interp.turn 17001779838826559597

MojoGrimoire.Interp.await 3059044670996288778

MojoGrimoire.Interp.waitFor 10813680230494970671
```
