import VersoManual
import MojoGrimoire.Soundness.InitializerRun
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Executing a block during construction" =>

:::moduleDocs
:::

Nested blocks need only leave the receiver ready for the paths they reach. Whenever the initializer finishes successfully, every field must be filled.

:::readable MojoGrimoire.Soundness.InitializerCalls MojoGrimoire.Soundness.InitializerCalls.mono
At smaller fuel, ordinary functions in the shared fragment can be called safely and the current initializer may construct another value of the same type. Both guarantees continue to hold as fuel decreases.
:::

:::readable MojoGrimoire.Soundness.InitializerPost MojoGrimoire.Soundness.InitializerExit MojoGrimoire.Soundness.InitializerRuns
With safe calls at smaller fuel, a block runs from any compatible store. On fallthrough it keeps the surrounding bindings. Among existing cells it may change the receiver and ordinary scalar parameters. Each blank at fallthrough must lie under an outgoing pending path. A return instead leaves the entire receiver ready and each borrowed parameter holding a whole value of its type after cleanup.
:::

:::readable MojoGrimoire.Soundness.ReceiverSafe MojoGrimoire.Soundness.InitializerReady
When the lifetime of the receiver may end, its cell must be empty or hold a whole value. After a branch the pending paths alone cannot tell which of these cases holds. A fallthrough must meet both the path requirement and the lifetime requirement.
:::

:::readable MojoGrimoire.Soundness.InitializerInput.preserve MojoGrimoire.Soundness.InitializerInput.overwrite MojoGrimoire.Soundness.InitializerInput.post
Changes confined to scalar parameters leave the receiver intact. In particular they preserve an empty receiver.
:::

:::readable MojoGrimoire.Soundness.InitializerPost.next MojoGrimoire.Soundness.InitializerPost.trans MojoGrimoire.Soundness.InitializerPost.exit
A block supplies the input to the next block. The receiver may have changed, so the next block cannot assume it is empty. Successive updates to the receiver and to parameter cells compose even if a later statement returns.
:::

:::readable MojoGrimoire.Soundness.InitializerPost.cleanup
Both fallthrough and a bare return end the owned parameters while leaving the completed receiver and borrowed parameters intact.
:::

:::readable MojoGrimoire.Soundness.InitializerRuns.start MojoGrimoire.Soundness.InitializerRuns.weaken MojoGrimoire.Soundness.InitializerRuns.dead MojoGrimoire.Soundness.InitializerRuns.cons
A block may start from a stronger lifetime guarantee or promise fewer initialized paths than it actually establishes. A weaker outgoing guarantee may permit ending the lifetime only if the original one already did. A statement and the rest of a block run in sequence when the statement provides the receiver needed at the next step. A return skips that step, so no fallthrough requirements apply.
:::

:::readable MojoGrimoire.Soundness.execInitializerIf MojoGrimoire.Soundness.execInitializerWhile
An `if` evaluates its condition and runs just the selected arm. That arm is among those whose validation requires a ready receiver on entry. A `while` tests again after each completed iteration, which must restore readiness for the test. A false test ends the loop without undoing changes made by the test itself. A return propagates through all enclosing branches and loops.
:::

```pins
MojoGrimoire.Soundness.InitializerPost 10569617305231203713

MojoGrimoire.Soundness.InitializerRuns 5513702675543998261

MojoGrimoire.Soundness.InitializerInput.overwrite 3146371224350319667

MojoGrimoire.Soundness.InitializerInput.post 12207916532581539744

MojoGrimoire.Soundness.InitializerPost.next 14796300445478627905

MojoGrimoire.Soundness.InitializerPost.trans 15118104874086917034

MojoGrimoire.Soundness.InitializerRuns.weaken 9001331344794374328

MojoGrimoire.Soundness.execInitializerIf 15169090146015378725

MojoGrimoire.Soundness.execInitializerWhile 9311154947313431394

MojoGrimoire.Soundness.InitializerExit 3838816597077401555

MojoGrimoire.Soundness.InitializerPost.exit 15086812669548143325

MojoGrimoire.Soundness.InitializerRuns.dead 9158547327666564623

MojoGrimoire.Soundness.InitializerRuns.cons 18398779817718254233

MojoGrimoire.Soundness.ReceiverSafe 6768191197874703024

MojoGrimoire.Soundness.InitializerReady 3397806633040560592

MojoGrimoire.Soundness.InitializerInput.preserve 4249273362340992840

MojoGrimoire.Soundness.InitializerPost.cleanup 9970394713930491469

MojoGrimoire.Soundness.InitializerRuns.start 16772876417078913896

MojoGrimoire.Soundness.InitializerCalls 18320023206461015401

MojoGrimoire.Soundness.InitializerCalls.mono 8404843748607933290
```
