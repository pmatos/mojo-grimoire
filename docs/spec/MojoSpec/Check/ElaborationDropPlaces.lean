import VersoManual
import MojoGrimoire.Check.ElaborationDropPlaces
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The indices of a wrapped place" =>

:::moduleDocs (fingerprint := "12838758621467050659")
:::

The checks of a place's indices are tracked at a wrapping of the place. A constant operation has no releases, so a wrapping of an index is a constant exactly where the index is the same constant: the second wrapper is only around an index that holds a hidden cell, which no constant does. So the wrapping checks the same constant bounds.

:::readable MojoGrimoire.Check.TypeCleanup.const_wraps MojoGrimoire.Check.TypeCleanup.wraps_const MojoGrimoire.Check.TypeCleanup.const_temps MojoGrimoire.Check.TypeCleanup.inner_const_iff (fingerprint := "11674806598100592726")
A wrapping is a constant only where the expression it wraps is the same constant, and a constant's wrapping is the same constant. A constant holds no hidden cell, so an index and its wrapping, in its second wrapper too, are the same constant or none.
:::

:::readable MojoGrimoire.Check.TypeCleanup.follows_instThrow MojoGrimoire.Check.TypeCleanup.tracks_instThrow MojoGrimoire.Check.TypeCleanup.follows_instFail MojoGrimoire.Check.TypeCleanup.tracks_instFail (fingerprint := "8387888238133550127")
A rejection of the instantiation phase tracks itself in two states of the same shape, whatever place it names, and so does a recorded failure outside instantiation.
:::

:::readable MojoGrimoire.Check.TypeCleanup.transferable_sameSuccess MojoGrimoire.Check.TypeCleanup.tracks_transferable MojoGrimoire.Check.TypeCleanup.tracks_mark (fingerprint := "17490730265063801169")
Whether a place may be transferred succeeds alike at places that are equal once erased, so it tracks in two quiet states of the same shape. Counting the changes recorded tracks itself.
:::

:::readable MojoGrimoire.Check.TypeCleanup.tracks_caughtTy MojoGrimoire.Check.TypeCleanup.tracks_throughGetter MojoGrimoire.Check.TypeCleanup.throughGetter_wraps MojoGrimoire.Check.TypeCleanup.requireOwnOrigin_step MojoGrimoire.Check.TypeCleanup.checkIndices_step MojoGrimoire.Check.TypeCleanup.indicesOf_step (fingerprint := "1692923519446179384")
Typing a place, with the unknown type where it cannot be typed, and whether a place goes through a struct's getter, track themselves in two states of the same shape, and a wrapping of a place goes through a getter where the place does. The check that a transferred wrapping of a place has an origin of its own, the checks of its indices, each indexed place typed before its index where it is asked to be, and the checks of its indices one by one, track those of the place when the induction holds below their measure.
:::
