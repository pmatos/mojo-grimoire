import VersoManual
import MojoGrimoire.Check.ElaborationDropPass
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Passing a wrapped place" =>

:::moduleDocs (fingerprint := "5943476038268105737")
:::

A place passed as an argument is read, copied, or required to be mutable. Each of these reads only the place with its releases erased and the bindings, so at a place and a wrapping of it, in two states of the same shape, each gives the same result, a failure included. A place through the element of an `Int` passed `mut` or `ref` has its indices checked again with every check on; that check is outside a quiet start, and is taken here as a premise.

:::readable MojoGrimoire.Check.TypeCleanup.tracks_implicitCopy MojoGrimoire.Check.TypeCleanup.tracks_requireMutable MojoGrimoire.Check.TypeCleanup.tracks_passPlace (fingerprint := "12456963156271106596")
The check of an implicit copy depends only on whether copies are checked, which two states of the same shape agree on. Requiring a place to be mutable reads only its variable's access and whether it goes through a transfer. So passing a place by any convention tracks at a wrapping of it.
:::

:::readable MojoGrimoire.Check.TypeCleanup.IntElemRerun MojoGrimoire.Check.TypeCleanup.tracks_rejectIntElemArg MojoGrimoire.Check.TypeCleanup.placeArg_tracks (fingerprint := "2107264718932439810")
*Definition: the rerun premise.* The check that rejects a place through the element of an `Int` tracks at a wrapping of the place. Given it where the convention is `mut` or `ref`, a place argument tracks a wrapping of it, with the place it is read from equal once its releases are erased, and the same mark.
:::
