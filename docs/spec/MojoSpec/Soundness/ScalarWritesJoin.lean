import VersoManual
import MojoGrimoire.Soundness.ScalarWritesJoin
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Effects of branches and repeated loop checks" =>

:::moduleDocs
:::

Changes from either branch contribute to the effects of a conditional. Repeating validation of a loop body does not add a new assignment site.

:::readable MojoGrimoire.Soundness.ScalarChanges.branches MojoGrimoire.Soundness.ScalarChanges.head
The branch join records the union of possible assignments on each side. The loop head combines the incoming state with the state after one trip through its body.
:::

:::readable MojoGrimoire.Soundness.ScalarChanges.backedge MojoGrimoire.Soundness.ScalarChanges.repeat
Checking the same loop body twice introduces no additional potentially occupied outer variable on the second check. A body exit from the second check satisfies the initialization facts at the head, so the next iteration can start there.
:::

```pins
MojoGrimoire.Soundness.ScalarChanges.branches 2946120137922291445

MojoGrimoire.Soundness.ScalarChanges.head 4974317195388854728

MojoGrimoire.Soundness.ScalarChanges.backedge 600935947738907947

MojoGrimoire.Soundness.ScalarChanges.repeat 16647708212385865269
```
