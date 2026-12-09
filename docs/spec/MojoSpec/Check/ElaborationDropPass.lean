import VersoManual
import MojoGrimoire.Check.ElaborationDropPass
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Passing a wrapped place" =>

:::moduleDocs
:::

A place passed as an argument is read, copied, or required to be mutable. Each of these reads only the place with its releases erased and the bindings, so at a place and a wrapping of it, in two states of the same shape, each gives the same result, a failure included. A place through the element of an `Int` passed `mut` or `ref` is passed as the temporary Mojo passes, which tracks at a wrapping of the place too.

:::readable MojoGrimoire.Check.TypeCleanup.tracks_implicitCopy MojoGrimoire.Check.TypeCleanup.tracks_requireMutable MojoGrimoire.Check.TypeCleanup.tracks_passPlace
The check of an implicit copy depends only on whether copies are checked, which two states of the same shape agree on. Requiring a place to be mutable reads only its variable's access and whether it goes through a transfer. So passing a place by any convention tracks at a wrapping of it.
:::

:::readable MojoGrimoire.Check.TypeCleanup.tracks_tryCatch_none MojoGrimoire.Check.TypeCleanup.tracks_intElemBool MojoGrimoire.Check.TypeCleanup.tracks_passIntElem
*Definition: the element of an `Int` at a wrapping.* Whether a place is the element of an `Int` depends only on the declared types of its bindings and the erased place, so the test tracks at a wrapping of it. So does passing the element as the temporary Mojo passes: the place is read, and a `mut` temporary must be mutable. A check that turns a failure into `none` tracks the same check that does.
:::

:::readable MojoGrimoire.Check.TypeCleanup.placeArg_tracks
A place argument tracks at a wrapping of it: its indices check, the temporary the element of an `Int` becomes, and passing the place at its convention all give the same result once its releases are erased, with the same mark.
:::

```pins
MojoGrimoire.Check.TypeCleanup.tracks_implicitCopy 8531438897278973059

MojoGrimoire.Check.TypeCleanup.tracks_requireMutable 10556075767564323356

MojoGrimoire.Check.TypeCleanup.tracks_passPlace 15469290042383111031

MojoGrimoire.Check.TypeCleanup.tracks_tryCatch_none 5883940597455464284

MojoGrimoire.Check.TypeCleanup.tracks_intElemBool 6671968723836373158

MojoGrimoire.Check.TypeCleanup.tracks_passIntElem 16801728054971785477

MojoGrimoire.Check.TypeCleanup.placeArg_tracks 15149581371039773115
```
