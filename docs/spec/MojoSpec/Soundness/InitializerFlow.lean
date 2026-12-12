import VersoManual
import MojoGrimoire.Soundness.InitializerFlow
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Receiver paths at branches and loops" =>

:::moduleDocs
:::

Any arm reaching the join with a blank field leaves that field pending after the branch. A loop of this fragment has no breaks. Its body cannot establish a new definite initialization at exit because a test that can fail might fail immediately.

:::readable MojoGrimoire.Soundness.PendingWithin MojoGrimoire.Soundness.ValidInitializer
Validation marks the end reachable exactly when the block’s syntax allows fallthrough. When execution reaches the end of a block, every pending path lies at or below a path that was pending at entry. The receiver frame and the links between lifetime marks persist along such paths. An early return instead requires a completed receiver.
:::

:::readable MojoGrimoire.Soundness.PendingWithin.trans MojoGrimoire.Soundness.PendingWithin.ready MojoGrimoire.Soundness.ValidInitializer.scoped
The relation on pending paths composes across blocks. A receiver ready at the more precise outgoing paths is also ready at the incoming paths. These blocks introduce no new local bindings to discharge on leaving a nested scope.
:::

:::readable MojoGrimoire.Soundness.ValidInitializer.arm MojoGrimoire.Soundness.ValidInitializer.branch
When both arms can reach their ends, a field is definitely initialized after the join only when both arms initialize it or preserve its initialization. The receiver from the selected arm meets the joined requirements, including for nested fields. If the joined record permits replacement, so does the record of each arm reaching it. A returning or impossible arm contributes no pending paths. When both arms return there is no further execution in this block. Validation still covers the remaining statements, and the end of the block stays unreachable.
:::

:::readable MojoGrimoire.Soundness.ValidInitializer.loop
The receiver is ready at the incoming pending paths both before the first test and after each iteration that reaches its end. A return inside the body leaves the initializer without testing the condition again. When the body can reach its end, the first joined head governs every iteration. If it permits replacement, the incoming record and the first body’s outgoing record both do too. Otherwise the second pass at a changed head establishes the body rule without requiring the receiver to be empty or whole at that head. In either case a possible false test leaves the incoming pending paths. If no such test is possible, the continuation stays unreachable.
:::

```pins
MojoGrimoire.Soundness.PendingWithin 12519302588559016487

MojoGrimoire.Soundness.ValidInitializer 5873952636887919498

MojoGrimoire.Soundness.PendingWithin.trans 16114453693371960994

MojoGrimoire.Soundness.PendingWithin.ready 1795461670974802608

MojoGrimoire.Soundness.ValidInitializer.scoped 15516597069240269641

MojoGrimoire.Soundness.ValidInitializer.branch 12429429090252123555

MojoGrimoire.Soundness.ValidInitializer.loop 4140713765540833301

MojoGrimoire.Soundness.ValidInitializer.arm 17844746715560931078
```
