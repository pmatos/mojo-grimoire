import VersoManual
import MojoGrimoire.Check.ElaborationDropIndexLists
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "A list literal as an index" =>

:::moduleDocs
:::

A list literal as the index of a list or an array is checked as an argument, and a wrapping of it under its own wrapper or under the index's second wrapper as a value. A literal whose type is not `Int` gives no `Int`, so both fail. A literal of `Int`s is checked the same way in both, up to how a misfit of its elements is reported, and what the argument reads late changes nothing.

:::readable MojoGrimoire.Check.TypeCleanup.finishLoads_ok MojoGrimoire.Check.TypeCleanup.loadLiteral_ok MojoGrimoire.Check.TypeCleanup.endDrops_ok MojoGrimoire.Check.TypeCleanup.typedFirst_ok MojoGrimoire.Check.TypeCleanup.copyLast_check MojoGrimoire.Check.TypeCleanup.expectArg_ok MojoGrimoire.Check.TypeCleanup.expectLiteralArg_ok
Loading a literal's getters immediately or deferring them preserves its type. Releases preserve the type too. A check with its typing first on a failure, or with its implicit copies last, succeeds only as the check does. A misfit check passes only at the expected type, and so does a literal's against a type other than `Bool`.
:::

:::readable MojoGrimoire.Check.TypeCleanup.list_notInt MojoGrimoire.Check.TypeCleanup.wrapped_notInt
A list literal whose type is not `Int` gives no `Int`, nor does a wrapping of it.
:::

:::readable MojoGrimoire.Check.TypeCleanup.passValue_read MojoGrimoire.Check.TypeCleanup.arg_notInt
A value passed by `read` is accepted as a value. A list literal whose type is not `Int` does not fit as the index of a list or an array.
:::

:::readable MojoGrimoire.Check.TypeCleanup.intElems_fits
How a call reports a misfit of a literal of `Int`s does not change whether it is accepted, nor the state it leaves.
:::

:::readable MojoGrimoire.Check.TypeCleanup.lateLocs_agrees MojoGrimoire.Check.TypeCleanup.lateLocsList_agrees MojoGrimoire.Check.TypeCleanup.nestedLocs_agrees
What an operand, a list of operands and an element of a literal read late is the same in a state, which it leaves as it was, and finding it never fails.
:::

:::readable MojoGrimoire.Check.TypeCleanup.copyLast_act_ok MojoGrimoire.Check.TypeCleanup.copyLast_fails_check MojoGrimoire.Check.TypeCleanup.copyLast_act_fails MojoGrimoire.Check.TypeCleanup.Tracks.copyLastBoth MojoGrimoire.Check.TypeCleanup.Tracks.copyLastLeft MojoGrimoire.Check.TypeCleanup.Tracks.copyLastIfListBoth MojoGrimoire.Check.TypeCleanup.Tracks.copyLastIfListLeft
Putting a check's implicit copies after its misfit leaves whether it succeeds as the check does, and a check that tracks another keeps tracking when either side defers its copies this way.
:::

```pins
MojoGrimoire.Check.TypeCleanup.finishLoads_ok 9783847950108558846

MojoGrimoire.Check.TypeCleanup.loadLiteral_ok 3235564060787392889

MojoGrimoire.Check.TypeCleanup.endDrops_ok 16871335294024158825

MojoGrimoire.Check.TypeCleanup.typedFirst_ok 8616639216776732458

MojoGrimoire.Check.TypeCleanup.copyLast_check 7477831240429340241

MojoGrimoire.Check.TypeCleanup.expectArg_ok 8607791848125703824

MojoGrimoire.Check.TypeCleanup.expectLiteralArg_ok 16373713822021986871

MojoGrimoire.Check.TypeCleanup.list_notInt 1597891195304128509

MojoGrimoire.Check.TypeCleanup.wrapped_notInt 18231218162453726206

MojoGrimoire.Check.TypeCleanup.passValue_read 13896754993431820388

MojoGrimoire.Check.TypeCleanup.arg_notInt 5445474150747638923

MojoGrimoire.Check.TypeCleanup.intElems_fits 10096934622074561745

MojoGrimoire.Check.TypeCleanup.lateLocs_agrees 10497492838872427627

MojoGrimoire.Check.TypeCleanup.lateLocsList_agrees 11229099268935570967

MojoGrimoire.Check.TypeCleanup.nestedLocs_agrees 2241610798803167340

MojoGrimoire.Check.TypeCleanup.copyLast_act_ok 16072730460874192723

MojoGrimoire.Check.TypeCleanup.copyLast_fails_check 1587166604990630614

MojoGrimoire.Check.TypeCleanup.copyLast_act_fails 13319698730560312362

MojoGrimoire.Check.TypeCleanup.Tracks.copyLastBoth 14990435809464109488

MojoGrimoire.Check.TypeCleanup.Tracks.copyLastLeft 11741193640908951466

MojoGrimoire.Check.TypeCleanup.Tracks.copyLastIfListBoth 15128166636694022247

MojoGrimoire.Check.TypeCleanup.Tracks.copyLastIfListLeft 1699703404784824137
```
