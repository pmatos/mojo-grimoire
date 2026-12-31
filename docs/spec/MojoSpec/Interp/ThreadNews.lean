import VersoManual
import MojoGrimoire.Interp.ThreadNews
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What a thread tells the others: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Interp.Wait MojoGrimoire.Interp.NewThread MojoGrimoire.Interp.Threads
*Definition: what a thread tells the others.* During its turn a thread can make
other threads, and at the end of the turn it can wait: for the end of another
thread, for a lock of C, or for a time. It also pauses where it sets a mark or jumps to one, but
then goes on at once. The machine holds this until the turn is over, and how
many other threads have not ended. Once a second thread has been made, it also
holds who has used which place.
:::

```pins
MojoGrimoire.Interp.Wait 7410546501250604302

MojoGrimoire.Interp.NewThread 4888078752101906461

MojoGrimoire.Interp.Threads 5255768951551084959
```
