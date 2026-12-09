import VersoManual
import MojoGrimoire.Check.ElaborationDropPass
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Passing a wrapped place" =>

:::moduleDocs (fingerprint := "9948311524463258376")
:::

A place passed as an argument is read, copied, or required to be mutable. Each of these reads only the place with its releases erased and the bindings, so at a place and a wrapping of it, in two states of the same shape, each gives the same result, a failure included. A place through the element of an `Int` passed `mut` or `ref` is passed as the temporary Mojo passes, which tracks at a wrapping of the place too.

:::readable MojoGrimoire.Check.TypeCleanup.tracks_implicitCopy MojoGrimoire.Check.TypeCleanup.tracks_requireMutable MojoGrimoire.Check.TypeCleanup.tracks_passPlace (fingerprint := "12456963156271106596")
The check of an implicit copy depends only on whether copies are checked, which two states of the same shape agree on. Requiring a place to be mutable reads only its variable's access and whether it goes through a transfer. So passing a place by any convention tracks at a wrapping of it.
:::

:::readable MojoGrimoire.Check.TypeCleanup.tracks_tryCatch_none MojoGrimoire.Check.TypeCleanup.tracks_intElemBool MojoGrimoire.Check.TypeCleanup.tracks_passIntElem (fingerprint := "6177142855308806907")
*Definition: the element of an `Int` at a wrapping.* Whether a place is the element of an `Int` depends only on the declared types of its bindings and the erased place, so the test tracks at a wrapping of it. So does passing the element as the temporary Mojo passes: the place is read, and a `mut` temporary must be mutable. A check that turns a failure into `none` tracks the same check that does.
:::

:::readable MojoGrimoire.Check.TypeCleanup.placeArg_tracks (fingerprint := "15149581371039773115")
A place argument tracks at a wrapping of it: its indices check, the temporary the element of an `Int` becomes, and passing the place at its convention all give the same result once its releases are erased, with the same mark.
:::
