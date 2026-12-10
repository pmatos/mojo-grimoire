import VersoManual
import MojoGrimoire.Check.ElaborationDropIndexStep
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The index step" =>

:::moduleDocs
:::

An index of a place that is not a list or an array is checked as an `Int` value, and so is its wrapping, under its own releases or in the index's second wrapper. An index of a list or an array is checked as an argument when it is a place, a list literal or a string, and as a value otherwise. A wrapping takes the same branch, but for a list literal under its own wrapper or under the second wrapper, which is checked as a value: a literal whose type is not `Int` fits neither, and a literal of `Int`s is checked by both as the same value. The second wrapper is never around a place or a string, which make no hidden cell.

:::readable MojoGrimoire.Check.TypeCleanup.Tracks.ofSame MojoGrimoire.Check.TypeCleanup.tracks_toCopyLast MojoGrimoire.Check.TypeCleanup.same_tail
A check that succeeds exactly as another does, with the same value and state, is tracked by what tracks the other. A check followed by the misfit of its type is tracked by the check of a value whose copy comes last when the value's check is. A check followed by one that never fails and changes nothing succeeds exactly as it does.
:::

:::readable MojoGrimoire.Check.TypeCleanup.deferList?_success MojoGrimoire.Check.TypeCleanup.intArg_same
A deferred literal argument has the successes of its match. A literal of `Int`s as the index of a list or an array is checked as an argument exactly as it is checked as an `Int` value followed by the misfit of its type.
:::

:::readable MojoGrimoire.Check.TypeCleanup.ArgForm MojoGrimoire.Check.TypeCleanup.checkIndex_arg MojoGrimoire.Check.TypeCleanup.checkIndex_val MojoGrimoire.Check.TypeCleanup.argForm_wraps
*Definition: an argument form.* An index is in an argument form when it is a place, a list literal or a string; the check of an index of a list or an array passes it as an argument then, and as a value otherwise. A wrapping is in an argument form only where the expression it wraps is.
:::

:::readable MojoGrimoire.Check.TypeCleanup.tracks_indexValue MojoGrimoire.Check.TypeCleanup.copyLast_listFails MojoGrimoire.Check.TypeCleanup.tracks_listMisfit MojoGrimoire.Check.TypeCleanup.listWraps_notInt
The check of an index as an `Int` value tracks at its wrapping, in the second wrapper too. A list literal whose type is not `Int`, and any wrapping of it, gives no `Int`, so it does not fit as the index of a list or an array in either form.
:::

:::readable MojoGrimoire.Check.TypeCleanup.checkIndex_step
The check of a wrapping of an index, under the second wrapper only for hidden cells inside it, tracks the check of the index when the induction holds below its measure and the releases of the wrapping are destructible.
:::

:::readable MojoGrimoire.Check.TypeCleanup.tracks_placeArg
*Lemma: a bare place as an assigned index.* Checking the place as the argument of the subscript tracks checking it as an `Int` value and fitting it, since the place read is the same check and the fit copies an `Int` implicitly and fails the same way otherwise.
:::

```pins
MojoGrimoire.Check.TypeCleanup.Tracks.ofSame 2412218658862229562

MojoGrimoire.Check.TypeCleanup.tracks_toCopyLast 6390349613532117700

MojoGrimoire.Check.TypeCleanup.same_tail 6102329817497651423

MojoGrimoire.Check.TypeCleanup.intArg_same 16215791706437247061

MojoGrimoire.Check.TypeCleanup.deferList?_success 7462011008572511530

MojoGrimoire.Check.TypeCleanup.ArgForm 876212167741596129

MojoGrimoire.Check.TypeCleanup.checkIndex_arg 11255386941400719322

MojoGrimoire.Check.TypeCleanup.checkIndex_val 9040412464754185379

MojoGrimoire.Check.TypeCleanup.argForm_wraps 16209632370884045392

MojoGrimoire.Check.TypeCleanup.tracks_indexValue 14654216941033032982

MojoGrimoire.Check.TypeCleanup.copyLast_listFails 1153779754466417889

MojoGrimoire.Check.TypeCleanup.tracks_listMisfit 11685873234477376814

MojoGrimoire.Check.TypeCleanup.listWraps_notInt 6321780792921496981

MojoGrimoire.Check.TypeCleanup.checkIndex_step 8346732627971670378

MojoGrimoire.Check.TypeCleanup.tracks_placeArg 16075474395527579757
```
