import VersoManual
import MojoGrimoire.Check.ElaborationDropFails
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Failure transfer" =>

:::moduleDocs
:::

Some checks catch a failure of a probe and go on: the check of an explicit copy takes a failed typing of its place for a type that is not `None`. Where the source probe fails, the probe of the wrapping must fail too, which following alone does not say. A check tracks another when it follows it and fails whenever the other fails, not necessarily with the same error. A check of a place on its own is the same check at a wrapping of the place, so in two states of the same shape it succeeds in one exactly when it succeeds in the other, and its failure transfers by following the other way round.

:::readable MojoGrimoire.Check.TypeCleanup.Fails MojoGrimoire.Check.TypeCleanup.Tracks
*Definition: tracking a check.* A check fails where another fails, from two states, when it fails from the second whenever the other fails from the first. It tracks the other when it also follows it.
:::

:::readable MojoGrimoire.Check.TypeCleanup.Fails.back MojoGrimoire.Check.TypeCleanup.Tracks.never
A check that another follows the other way round fails where the other fails. A check that never fails is tracked by anything that follows it.
:::

:::readable MojoGrimoire.Check.TypeCleanup.Tracks.bind MojoGrimoire.Check.TypeCleanup.Tracks.pure MojoGrimoire.Check.TypeCleanup.Tracks.ite MojoGrimoire.Check.TypeCleanup.Tracks.discard MojoGrimoire.Check.TypeCleanup.tracks_throw MojoGrimoire.Check.TypeCleanup.tracks_lift MojoGrimoire.Check.TypeCleanup.Tracks.reads
Tracking composes along a sequence of checks, through a branch on the same condition and when the value is discarded. Returning related values tracks, a rejection tracks any rejection, a result of the program's tables tracks itself, and two reads that give the same value either way round track each other.
:::

:::readable MojoGrimoire.Check.TypeCleanup.tracks_placeTy MojoGrimoire.Check.TypeCleanup.tracks_use MojoGrimoire.Check.TypeCleanup.tracks_noOwn MojoGrimoire.Check.TypeCleanup.tracks_transfer MojoGrimoire.Check.TypeCleanup.tracks_subscript
The type of a place, its read or copy, whether it has no origin of its own, its transfer and its subscript track themselves at places that are equal once erased, in two quiet states of the same shape.
:::

:::readable MojoGrimoire.Check.TypeCleanup.catch_ok MojoGrimoire.Check.TypeCleanup.tracks_tryCatch_const
A check that handles a failure succeeds as the check does when the check succeeds. A check that turns a failure into a constant tracks the same check that does.
:::

:::readable MojoGrimoire.Check.TypeCleanup.lacked_same MojoGrimoire.Check.TypeCleanup.tracks_lacked
The rule of a member that a struct's name lacks has the same verdict in states that declare the same variables, at places that differ only inside subscripts.
:::

```pins
MojoGrimoire.Check.TypeCleanup.Fails 4123602519391175071

MojoGrimoire.Check.TypeCleanup.Tracks 18146483844380548196

MojoGrimoire.Check.TypeCleanup.Fails.back 8030930710084686541

MojoGrimoire.Check.TypeCleanup.Tracks.never 13779269672590897463

MojoGrimoire.Check.TypeCleanup.Tracks.bind 13017571726213903783

MojoGrimoire.Check.TypeCleanup.Tracks.pure 139733357636252852

MojoGrimoire.Check.TypeCleanup.Tracks.ite 12449176848851141223

MojoGrimoire.Check.TypeCleanup.Tracks.discard 17572011067203796337

MojoGrimoire.Check.TypeCleanup.tracks_throw 14001714794771232314

MojoGrimoire.Check.TypeCleanup.tracks_lift 13823677263951401941

MojoGrimoire.Check.TypeCleanup.Tracks.reads 3427776898776759705

MojoGrimoire.Check.TypeCleanup.tracks_placeTy 5475364386121582792

MojoGrimoire.Check.TypeCleanup.tracks_use 5573650739398728011

MojoGrimoire.Check.TypeCleanup.tracks_noOwn 4543125280132962894

MojoGrimoire.Check.TypeCleanup.tracks_transfer 16095248537527026353

MojoGrimoire.Check.TypeCleanup.tracks_subscript 14423330851383819880

MojoGrimoire.Check.TypeCleanup.catch_ok 2324303715498622980

MojoGrimoire.Check.TypeCleanup.tracks_tryCatch_const 2821468550997641334

MojoGrimoire.Check.TypeCleanup.lacked_same 403246672041412085

MojoGrimoire.Check.TypeCleanup.tracks_lacked 14073982178161928825
```
