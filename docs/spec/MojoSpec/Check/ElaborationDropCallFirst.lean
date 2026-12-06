import VersoManual
import MojoGrimoire.Check.ElaborationDropCallFirst
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The first checks of a wrapped call" =>

:::moduleDocs (fingerprint := "2604142459557171587")
:::

Before a call reads its first argument, it types the receiver of an in-place method, or the other arguments of a subscript of a struct, and then forgets what it changed. With the arguments wrapped, that typing succeeds and fails alike, so the call goes on from the same state. A subscript's typing tolerates one error, so the two failures must agree on it.

:::readable MojoGrimoire.Check.TypeCleanup.tracks_inTypePhase MojoGrimoire.Check.TypeCleanup.firstLoop MojoGrimoire.Check.TypeCleanup.intInit MojoGrimoire.Check.TypeCleanup.typings MojoGrimoire.Check.TypeCleanup.FirstClass MojoGrimoire.Check.TypeCleanup.typings_attach (fingerprint := "17763157781838654903")
A typing in the type phase tracks its source when it does from the type-phase forms of the two states. A subscript's other arguments are typed in turn against its parameters, and the one error tolerated there is `noMatchingInit` of `Int`. The premise of that typing says that its two failures are both the tolerated error or neither is.
:::

:::readable MojoGrimoire.Check.TypeCleanup.typeFirst_inPlace MojoGrimoire.Check.TypeCleanup.tolerate MojoGrimoire.Check.TypeCleanup.tolerate_run MojoGrimoire.Check.TypeCleanup.typeFirst_getitem MojoGrimoire.Check.TypeCleanup.typeFirst_other (fingerprint := "17870915186906654279")
The first typing runs one of three typings, by the callee, and then returns to the state it started in: the receiver's, the subscript's with its tolerated error caught, or none.
:::

:::readable MojoGrimoire.Check.TypeCleanup.firstStep MojoGrimoire.Check.TypeCleanup.firstLoop_cons MojoGrimoire.Check.TypeCleanup.firstLoop_none MojoGrimoire.Check.TypeCleanup.tracks_restore MojoGrimoire.Check.TypeCleanup.tracks_tolerate MojoGrimoire.Check.TypeCleanup.typeFirst_step (fingerprint := "17767684732836168778")
The subscript's typing takes one argument at a time. A check that returns to its start state tracks its source when what it runs does, and the caught typing does when the failures agree on the tolerated error. So the whole first typing tracks its source.
:::

:::readable MojoGrimoire.Check.TypeCleanup.Tracks.ite2 MojoGrimoire.Check.TypeCleanup.tracks_firstStep MojoGrimoire.Check.TypeCleanup.tracks_firstLoop (fingerprint := "11229654459811059769")
A choice between two checks tracks its source when its condition holds exactly where the source's does. A wrapped argument is a place exactly where its source is, so the typing of each argument, and of all of them, tracks its source.
:::

:::readable MojoGrimoire.Check.TypeCleanup.Wraps.notPlace MojoGrimoire.Check.TypeCleanup.requireInPlace_other MojoGrimoire.Check.TypeCleanup.tracks_requireInPlace MojoGrimoire.Check.TypeCleanup.findTy_same MojoGrimoire.Check.TypeCleanup.tracks_rejectCalledVar (fingerprint := "9233454465959256688")
The receiver of an in-place method must be able to change in both, a wrapped place or in neither. A variable in scope has the same type in two states of the same shape, so a call of a variable is rejected in both.
:::
