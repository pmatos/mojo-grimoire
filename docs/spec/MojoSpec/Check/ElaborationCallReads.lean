import VersoManual
import MojoGrimoire.Check.ElaborationCallReads
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Reading call operands at their saved positions" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.CallInput.consumedArgs_places MojoGrimoire.Check.CallInput.recheckIntElemArgs_places MojoGrimoire.Check.CallInput.named_rechecks MojoGrimoire.Check.CallInput.plain_literals MojoGrimoire.Check.CallInput.no_cleanup MojoGrimoire.Check.CallInput.forM_checkArgLiteralDrops_places
Checking the whole named operands again at their original change marks reads the same whole variables. A list of ordinary variable operands carries no deferred literal or getter cleanup and no transferred receiver, so it checks no deferred drops.
:::

:::readable MojoGrimoire.Check.CallInput.finish_storage MojoGrimoire.Check.CallInput.whole_storage
Completing a call may update prior changes or invalidate another reference. It preserves all variable records, phase and reachability. Each directly named whole value remains readable until its selected destruction point.
:::

```pins
MojoGrimoire.Check.CallInput.consumedArgs_places 12669916552888804450

MojoGrimoire.Check.CallInput.recheckIntElemArgs_places 15931889769643702087

MojoGrimoire.Check.CallInput.named_rechecks 16805762977162392585

MojoGrimoire.Check.CallInput.plain_literals 6523175356942956401

MojoGrimoire.Check.CallInput.no_cleanup 7477371539990852836

MojoGrimoire.Check.CallInput.forM_checkArgLiteralDrops_places 6391519442697214407

MojoGrimoire.Check.CallInput.finish_storage 16901180287876309124

MojoGrimoire.Check.CallInput.whole_storage 9869708462804036284
```
