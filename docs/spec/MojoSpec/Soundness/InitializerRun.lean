import VersoManual
import MojoGrimoire.Soundness.InitializerRun
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Executing a block during construction" =>

:::moduleDocs
:::

Nested blocks need only leave the receiver ready for the paths they reach. Whenever the initializer finishes successfully, every field must be filled.

:::readable MojoGrimoire.Soundness.InitializerPost MojoGrimoire.Soundness.InitializerRuns
With safe calls at smaller fuel, a block runs from any compatible store. It keeps the surrounding bindings. Among existing cells it may change the receiver and ordinary scalar parameters. Each blank at the end must lie under an outgoing pending path.
:::

:::readable MojoGrimoire.Soundness.InitializerInput.overwrite MojoGrimoire.Soundness.InitializerInput.post
Changes confined to scalar parameters leave the receiver intact. In particular they preserve an empty receiver.
:::

:::readable MojoGrimoire.Soundness.InitializerPost.next MojoGrimoire.Soundness.InitializerPost.trans
A block supplies the input to the next block. The receiver may have changed, so the next block cannot assume it is empty. Successive updates to the receiver and to parameter cells compose.
:::

:::readable MojoGrimoire.Soundness.InitializerRuns.weaken MojoGrimoire.Soundness.InitializerRuns.prepend
A block may promise fewer initialized paths than it actually establishes. A statement and the rest of a block run in sequence when the statement provides the receiver needed at the next step.
:::

:::readable MojoGrimoire.Soundness.execInitializerIf MojoGrimoire.Soundness.execInitializerWhile
An `if` evaluates its condition and runs just the selected arm. A `while` tests again after each completed iteration, which must restore readiness for the test. A false test ends the loop without undoing changes made by the test itself.
:::

```pins
MojoGrimoire.Soundness.InitializerPost 10569617305231203713

MojoGrimoire.Soundness.InitializerRuns 5570661053803689947

MojoGrimoire.Soundness.InitializerInput.overwrite 3146371224350319667

MojoGrimoire.Soundness.InitializerInput.post 12207916532581539744

MojoGrimoire.Soundness.InitializerPost.next 14796300445478627905

MojoGrimoire.Soundness.InitializerPost.trans 15118104874086917034

MojoGrimoire.Soundness.InitializerRuns.weaken 15729049303839986421

MojoGrimoire.Soundness.InitializerRuns.prepend 96658552751505270

MojoGrimoire.Soundness.execInitializerIf 13147128536090735298

MojoGrimoire.Soundness.execInitializerWhile 13767172799867670173
```
