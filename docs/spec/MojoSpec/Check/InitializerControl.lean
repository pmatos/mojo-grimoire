import VersoManual
import MojoGrimoire.Check.InitializerControl
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Control flow during initialization" =>

:::moduleDocs
:::

An initializer must make each field ready before reading it, on every path that reaches the read. An assignment in a loop alone cannot guarantee this after the loop.

:::readable MojoGrimoire.Check.checkCond_eq MojoGrimoire.Check.checkScope_block
The condition of an `if` or `while` must have type `Bool`. When the block adds no bindings, leaving its scope preserves that state.
:::

:::readable MojoGrimoire.Check.checkStmt_if MojoGrimoire.Check.joinStates_live
The two arms start with the same bindings, after evaluating the condition. Both arms contribute events and loop edges. When both can reach their ends, a part that may be uninitialized on either path remains pending after the join.
:::

:::readable MojoGrimoire.Check.join_last MojoGrimoire.Check.branch_last MojoGrimoire.Check.loop_last
Consider a receiver whose binding follows the ordinary parameters. When those parameter records agree, only the receiver record can differ after the join. A branch combines the pending paths of both arms. A loop keeps the incoming pending paths.
:::

:::readable MojoGrimoire.Check.checkStmt_while
For a loop with no `break` or `continue` of its own, validation first covers the condition and body from the incoming state. When validation revisits a changed loop head, it covers both again. The result may update ownership information even though the body might never run.
:::

:::readable MojoGrimoire.Check.initPart_covered
Filling a field can remove a pending path or replace it with more specific paths. It cannot introduce pending parts outside the ones that were already pending.
:::

:::readable MojoGrimoire.Check.QuietBlock MojoGrimoire.Check.QuietBlock.nil MojoGrimoire.Check.QuietBlock.assign MojoGrimoire.Check.QuietBlock.branch MojoGrimoire.Check.QuietBlock.loop MojoGrimoire.Check.QuietBlock.outside
An empty block has no loop exits and can reach its end. Assignments preserve this property, as do branches whose arms both have it. A nested loop contributes no exit to the surrounding block. Such a block has no reachable `break` or `continue` outside a loop.
:::

```pins
MojoGrimoire.Check.checkCond_eq 11488754505717914633

MojoGrimoire.Check.checkScope_block 392249532347029117

MojoGrimoire.Check.checkStmt_if 16952286764004534783

MojoGrimoire.Check.joinStates_live 17454449579247185730

MojoGrimoire.Check.join_last 8822037092550381017

MojoGrimoire.Check.branch_last 7834213295498656063

MojoGrimoire.Check.loop_last 14937984440980666392

MojoGrimoire.Check.checkStmt_while 7724941109964427435

MojoGrimoire.Check.initPart_covered 200678378490168322

MojoGrimoire.Check.QuietBlock 14340112652257116111

MojoGrimoire.Check.QuietBlock.nil 1031523341810190369

MojoGrimoire.Check.QuietBlock.assign 15296932125953818407

MojoGrimoire.Check.QuietBlock.branch 128491827893336009

MojoGrimoire.Check.QuietBlock.loop 10116348735329382553

MojoGrimoire.Check.QuietBlock.outside 3700480617627777680
```
