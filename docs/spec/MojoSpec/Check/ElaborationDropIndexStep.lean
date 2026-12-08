import VersoManual
import MojoGrimoire.Check.ElaborationDropIndexStep
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The index step" =>

:::moduleDocs (fingerprint := "2075127224411578442")
:::

An index of a place that is not a list or an array is checked as an `Int` value, and so is its wrapping, under its own releases or in the index's second wrapper. An index of a list or an array is checked as an argument when it is a place, a list literal or a string, and as a value otherwise. A wrapping takes the same branch, but for a list literal under its own wrapper or under the second wrapper, which is checked as a value: a literal whose type is not `Int` fits neither, and a literal of `Int`s is checked by both as the same value. The second wrapper is never around a place or a string, which make no hidden cell.

:::readable MojoGrimoire.Check.TypeCleanup.Tracks.ofSame MojoGrimoire.Check.TypeCleanup.tracks_toCopyLast MojoGrimoire.Check.TypeCleanup.same_tail (fingerprint := "8736333024572262541")
A check that succeeds exactly as another does, with the same value and state, is tracked by what tracks the other. A check followed by the misfit of its type is tracked by the check of a value whose copy comes last when the value's check is. A check followed by one that never fails and changes nothing succeeds exactly as it does.
:::

:::readable MojoGrimoire.Check.TypeCleanup.intArg_same (fingerprint := "17572716618505945022")
A literal of `Int`s as the index of a list or an array is checked as an argument exactly as it is checked as an `Int` value followed by the misfit of its type.
:::

:::readable MojoGrimoire.Check.TypeCleanup.ArgForm MojoGrimoire.Check.TypeCleanup.checkIndex_arg MojoGrimoire.Check.TypeCleanup.checkIndex_val MojoGrimoire.Check.TypeCleanup.argForm_wraps (fingerprint := "10093964488940325658")
*Definition: an argument form.* An index is in an argument form when it is a place, a list literal or a string; the check of an index of a list or an array passes it as an argument then, and as a value otherwise. A wrapping is in an argument form only where the expression it wraps is.
:::

:::readable MojoGrimoire.Check.TypeCleanup.tracks_indexValue MojoGrimoire.Check.TypeCleanup.copyLast_listFails MojoGrimoire.Check.TypeCleanup.tracks_listMisfit MojoGrimoire.Check.TypeCleanup.listWraps_notInt (fingerprint := "7469814398092999340")
The check of an index as an `Int` value tracks at its wrapping, in the second wrapper too. A list literal whose type is not `Int`, and any wrapping of it, gives no `Int`, so it does not fit as the index of a list or an array in either form.
:::

:::readable MojoGrimoire.Check.TypeCleanup.checkIndex_step (fingerprint := "8346732627971670378")
The check of a wrapping of an index, under the second wrapper only for hidden cells inside it, tracks the check of the index when the induction holds below its measure and the releases of the wrapping are destructible.
:::

:::readable MojoGrimoire.Check.TypeCleanup.tracks_placeArg (fingerprint := "6514468909915505422")
*Lemma: a bare place as an assigned index.* Checking the place as the argument of the subscript tracks checking it as an `Int` value and fitting it, since the place read is the same check and the fit copies an `Int` implicitly and fails the same way otherwise.
:::
