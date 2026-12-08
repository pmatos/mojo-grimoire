import VersoManual
import MojoGrimoire.Check.ElaborationCallReads
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Reading call operands at their saved positions" =>

:::moduleDocs (fingerprint := "12382673017434720384")
:::

:::readable MojoGrimoire.Check.CallInput.named_rechecks MojoGrimoire.Check.CallInput.plain_literals MojoGrimoire.Check.CallInput.no_cleanup MojoGrimoire.Check.CallInput.forM_checkArgLiteralDrops_places (fingerprint := "14449082328744616336")
Checking the whole named operands again at their original change marks reads the same whole variables. A list of ordinary variable operands carries no deferred literal or getter cleanup, so it defers no drops of its own.
:::

:::readable MojoGrimoire.Check.CallInput.finish_storage MojoGrimoire.Check.CallInput.whole_storage (fingerprint := "3513745535191792891")
Completing a call may update prior changes or invalidate another reference. It preserves all variable records, phase and reachability. Each directly named whole value remains readable until its selected destruction point.
:::
