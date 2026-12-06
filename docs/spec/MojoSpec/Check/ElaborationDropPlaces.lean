import VersoManual
import MojoGrimoire.Check.ElaborationDropPlaces
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The indices of a wrapped place" =>

:::moduleDocs (fingerprint := "6261259047315147554")
:::

The checks of a place's indices follow at a wrapping of the place. A wrapping of an index is a constant only where the index is the same constant, so the wrapping checks the same constant bounds or none, and outside instantiation those checks change nothing on success.

:::readable MojoGrimoire.Check.TypeCleanup.const_wraps MojoGrimoire.Check.TypeCleanup.inner_const (fingerprint := "8066238532768573861")
A wrapping, and an inner operand, is a constant only where the expression it wraps is the same constant.
:::

:::readable MojoGrimoire.Check.TypeCleanup.Stays MojoGrimoire.Check.TypeCleanup.Stays.bind MojoGrimoire.Check.TypeCleanup.Stays.pure MojoGrimoire.Check.TypeCleanup.stays_instThrow MojoGrimoire.Check.TypeCleanup.stays_instFail (fingerprint := "2781617721647853845")
*Definition: staying.* A check stays at a state when it leaves the state as it was whenever it succeeds. Staying composes, returning a value stays, and so do a rejection of the instantiation phase and, outside instantiation, a failure recorded for it.
:::

:::readable MojoGrimoire.Check.TypeCleanup.follows_instThrow MojoGrimoire.Check.TypeCleanup.follows_instFail MojoGrimoire.Check.TypeCleanup.Follows.stays (fingerprint := "13713855958818500433")
A rejection of the instantiation phase follows itself in two states of the same shape, whatever place it names, and so does a recorded failure outside instantiation. A check that stays follows doing nothing.
:::

:::readable MojoGrimoire.Check.TypeCleanup.transferable_sameSuccess (fingerprint := "11762863239715359347")
Whether a place may be transferred succeeds alike at places that are equal once erased.
:::

:::readable MojoGrimoire.Check.TypeCleanup.requireOwnOrigin_step MojoGrimoire.Check.TypeCleanup.checkIndices_step MojoGrimoire.Check.TypeCleanup.indicesOf_step (fingerprint := "5234016596485135624")
The check that a transferred wrapping of a place has an origin of its own, the checks of its indices with the place typed first on a failure, and the checks of its indices one by one, follow those of the place when the induction holds below their measure.
:::
