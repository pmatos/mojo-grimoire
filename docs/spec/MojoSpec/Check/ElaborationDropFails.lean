import VersoManual
import MojoGrimoire.Check.ElaborationDropFails
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Failure transfer" =>

:::moduleDocs (fingerprint := "16675227215528789689")
:::

Some checks catch a failure of a probe and go on: the check of an explicit copy takes a failed typing of its place for a type that is not `None`. Where the source probe fails, the probe of the wrapping must fail too, which following alone does not say. A check tracks another when it follows it and fails whenever the other fails, not necessarily with the same error. A check of a place on its own is the same check at a wrapping of the place, so in two states of the same shape it succeeds in one exactly when it succeeds in the other, and its failure transfers by following the other way round.

:::readable MojoGrimoire.Check.TypeCleanup.Fails MojoGrimoire.Check.TypeCleanup.Tracks (fingerprint := "15079010023934701628")
*Definition: tracking a check.* A check fails where another fails, from two states, when it fails from the second whenever the other fails from the first. It tracks the other when it also follows it.
:::

:::readable MojoGrimoire.Check.TypeCleanup.Fails.back MojoGrimoire.Check.TypeCleanup.Tracks.never (fingerprint := "1450546191344977445")
A check that another follows the other way round fails where the other fails. A check that never fails is tracked by anything that follows it.
:::

:::readable MojoGrimoire.Check.TypeCleanup.Tracks.bind MojoGrimoire.Check.TypeCleanup.Tracks.pure MojoGrimoire.Check.TypeCleanup.Tracks.ite MojoGrimoire.Check.TypeCleanup.Tracks.ite2 MojoGrimoire.Check.TypeCleanup.Tracks.discard MojoGrimoire.Check.TypeCleanup.tracks_throw MojoGrimoire.Check.TypeCleanup.tracks_lift MojoGrimoire.Check.TypeCleanup.Tracks.reads (fingerprint := "12782691136692648232")
Tracking composes along a sequence of checks, through a branch on the same condition or on two conditions that hold together, and when the value is discarded. Returning related values tracks, a rejection tracks any rejection, a result of the program's tables tracks itself, and two reads that give the same value either way round track each other.
:::

:::readable MojoGrimoire.Check.TypeCleanup.tracks_placeTy MojoGrimoire.Check.TypeCleanup.tracks_use MojoGrimoire.Check.TypeCleanup.tracks_noOwn MojoGrimoire.Check.TypeCleanup.tracks_transfer MojoGrimoire.Check.TypeCleanup.tracks_subscript (fingerprint := "12744886800533985012")
The type of a place, its read or copy, whether it has no origin of its own, its transfer and its subscript track themselves at places that are equal once erased, in two quiet states of the same shape.
:::

:::readable MojoGrimoire.Check.TypeCleanup.catch_ok MojoGrimoire.Check.TypeCleanup.typedFirst_fails MojoGrimoire.Check.TypeCleanup.Tracks.typedFirst (fingerprint := "1773435856279079992")
A check that handles a failure succeeds as the check does when the check succeeds. A check whose operands are typed first on a failure fails whenever the check fails, and succeeds only when it succeeds, so it is tracked when the check is.
:::
