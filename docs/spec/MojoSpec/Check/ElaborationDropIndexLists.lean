import VersoManual
import MojoGrimoire.Check.ElaborationDropIndexLists
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "A list literal as an index" =>

:::moduleDocs (fingerprint := "11239974297782406056")
:::

A list literal as the index of a list or an array is checked as an argument, and a wrapping of it under its own wrapper or under the index's second wrapper as a value. A literal whose type is not `Int` gives no `Int`, so both fail. A literal of `Int`s is checked the same way in both, up to how a misfit of its elements is reported, and what the argument reads late changes nothing.

:::readable MojoGrimoire.Check.TypeCleanup.finishLoads_ok MojoGrimoire.Check.TypeCleanup.endDrops_ok MojoGrimoire.Check.TypeCleanup.typedFirst_ok MojoGrimoire.Check.TypeCleanup.copyLast_check MojoGrimoire.Check.TypeCleanup.expectArg_ok (fingerprint := "11319631611919311172")
Finishing the loads of a literal's getters, and releases, give the type they are handed. A check with its typing first on a failure, or with its implicit copies last, succeeds only as the check does. A misfit check passes only at the expected type.
:::

:::readable MojoGrimoire.Check.TypeCleanup.list_notInt MojoGrimoire.Check.TypeCleanup.wrapped_notInt (fingerprint := "3784236373490073388")
A list literal whose type is not `Int` gives no `Int`, nor does a wrapping of it.
:::

:::readable MojoGrimoire.Check.TypeCleanup.passValue_read MojoGrimoire.Check.TypeCleanup.arg_notInt (fingerprint := "851161547216193817")
A value passed by `read` is accepted as a value. A list literal whose type is not `Int` does not fit as the index of a list or an array.
:::

:::readable MojoGrimoire.Check.TypeCleanup.intElems_fits (fingerprint := "10096934622074561745")
How a call reports a misfit of a literal of `Int`s does not change whether it is accepted, nor the state it leaves.
:::

:::readable MojoGrimoire.Check.TypeCleanup.lateLocs_agrees MojoGrimoire.Check.TypeCleanup.lateLocsList_agrees MojoGrimoire.Check.TypeCleanup.nestedLocs_agrees (fingerprint := "8663508520586412856")
What an operand, a list of operands and an element of a literal read late is the same in a state, which it leaves as it was, and finding it never fails.
:::

:::readable MojoGrimoire.Check.TypeCleanup.copyLast_act_ok MojoGrimoire.Check.TypeCleanup.copyLast_fails_check MojoGrimoire.Check.TypeCleanup.copyLast_act_fails MojoGrimoire.Check.TypeCleanup.Tracks.copyLastBoth MojoGrimoire.Check.TypeCleanup.Tracks.copyLastLeft MojoGrimoire.Check.TypeCleanup.Tracks.copyLastIfListBoth MojoGrimoire.Check.TypeCleanup.Tracks.copyLastIfListLeft (fingerprint := "18369758178510570587")
Putting a check's implicit copies after its misfit leaves whether it succeeds as the check does, and a check that tracks another keeps tracking when either side defers its copies this way.
:::
