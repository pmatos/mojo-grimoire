import VersoManual
import MojoGrimoire.Soundness.InitializerFlow
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Receiver paths at branches and loops" =>

:::moduleDocs
:::

If one branch fills a field and the other leaves it blank, the joined state must still allow for that blank. A loop can run zero times, so its body cannot establish a new definite initialization at exit.

:::readable MojoGrimoire.Soundness.PendingWithin MojoGrimoire.Soundness.ValidInitializer
After a validated block of these assignments, branches and loops, every remaining pending path lies at or below a path that was pending at entry. The receiver frame persists, and the block runs to the outgoing pending paths.
:::

:::readable MojoGrimoire.Soundness.PendingWithin.trans MojoGrimoire.Soundness.PendingWithin.ready MojoGrimoire.Soundness.ValidInitializer.scoped
The relation on pending paths composes across blocks. A receiver ready at the more precise outgoing paths is also ready at the incoming paths. These blocks introduce no new local bindings to discharge on leaving a nested scope.
:::

:::readable MojoGrimoire.Soundness.ValidInitializer.branch
When both arms can reach their ends, a field is definitely initialized after the join only when both arms initialize it or preserve its initialization. The receiver from the selected arm meets the joined requirements, including for nested fields.
:::

:::readable MojoGrimoire.Soundness.ValidInitializer.loop
The receiver is ready at the incoming pending paths both before the first test and after each iteration. Even when validation revisits a changed loop head, those same pending paths apply on exit.
:::

```pins
MojoGrimoire.Soundness.PendingWithin 12519302588559016487

MojoGrimoire.Soundness.ValidInitializer 7459760217630787556

MojoGrimoire.Soundness.PendingWithin.trans 16114453693371960994

MojoGrimoire.Soundness.PendingWithin.ready 1795461670974802608

MojoGrimoire.Soundness.ValidInitializer.scoped 14111917604119323906

MojoGrimoire.Soundness.ValidInitializer.branch 9318543525484203369

MojoGrimoire.Soundness.ValidInitializer.loop 3704640144842619746
```
