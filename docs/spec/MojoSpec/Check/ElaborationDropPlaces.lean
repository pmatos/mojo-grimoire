import VersoManual
import MojoGrimoire.Check.ElaborationDropPlaces
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The indices of a wrapped place" =>

:::moduleDocs
:::

The checks of a place's indices are tracked at a wrapping of the place. A constant operation has no releases, so a wrapping of an index is a constant exactly where the index is the same constant: the second wrapper is only around an index that holds a hidden cell, which no constant does. So the wrapping checks the same constant bounds.

:::readable MojoGrimoire.Check.TypeCleanup.const_wraps MojoGrimoire.Check.TypeCleanup.wraps_const MojoGrimoire.Check.TypeCleanup.const_temps MojoGrimoire.Check.TypeCleanup.inner_const_iff
A wrapping is a constant only where the expression it wraps is the same constant, and a constant's wrapping is the same constant. A constant holds no hidden cell, so an index and its wrapping, in its second wrapper too, are the same constant or none.
:::

:::readable MojoGrimoire.Check.TypeCleanup.follows_instThrow MojoGrimoire.Check.TypeCleanup.tracks_instThrow MojoGrimoire.Check.TypeCleanup.follows_instFail MojoGrimoire.Check.TypeCleanup.tracks_instFail
A rejection of the instantiation phase tracks itself in two states of the same shape, whatever place it names, and so does a recorded failure outside instantiation.
:::

:::readable MojoGrimoire.Check.TypeCleanup.transferable_sameSuccess MojoGrimoire.Check.TypeCleanup.tracks_transferable MojoGrimoire.Check.TypeCleanup.tracks_mark
Whether a place may be transferred succeeds alike at places that are equal once erased, so it tracks in two quiet states of the same shape. Counting the changes recorded tracks itself.
:::

:::readable MojoGrimoire.Check.TypeCleanup.tracks_throughGetter MojoGrimoire.Check.TypeCleanup.throughGetter_wraps MojoGrimoire.Check.TypeCleanup.requireOwnOrigin_step MojoGrimoire.Check.TypeCleanup.checkIndices_step MojoGrimoire.Check.TypeCleanup.indicesOf_step
Whether a place goes through a struct's getter tracks itself in two states of the same shape, and a wrapping of a place goes through a getter where the place does. The check that a transferred wrapping of a place has an origin of its own, the checks of its indices, each indexed place typed before its index where it is asked to be, and the checks of its indices one by one, track those of the place when the induction holds below their measure.
:::

```pins
MojoGrimoire.Check.TypeCleanup.const_wraps 2947604920868903927

MojoGrimoire.Check.TypeCleanup.wraps_const 3669973902167258455

MojoGrimoire.Check.TypeCleanup.const_temps 6871389452709099785

MojoGrimoire.Check.TypeCleanup.inner_const_iff 8920521350621941840

MojoGrimoire.Check.TypeCleanup.follows_instThrow 16336136482639459817

MojoGrimoire.Check.TypeCleanup.tracks_instThrow 16569971957230065736

MojoGrimoire.Check.TypeCleanup.follows_instFail 2260845511857830720

MojoGrimoire.Check.TypeCleanup.tracks_instFail 13619054896148404813

MojoGrimoire.Check.TypeCleanup.transferable_sameSuccess 11762863239715359347

MojoGrimoire.Check.TypeCleanup.tracks_transferable 10581267419901387394

MojoGrimoire.Check.TypeCleanup.tracks_mark 18232226440687058652

MojoGrimoire.Check.TypeCleanup.requireOwnOrigin_step 7154703948618584267

MojoGrimoire.Check.TypeCleanup.checkIndices_step 15332661397864371196

MojoGrimoire.Check.TypeCleanup.indicesOf_step 6972039930950940

MojoGrimoire.Check.TypeCleanup.tracks_throughGetter 1529285224880712993

MojoGrimoire.Check.TypeCleanup.throughGetter_wraps 17371837701851584568
```
