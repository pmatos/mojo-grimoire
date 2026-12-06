import VersoManual
import MojoGrimoire.Check.ElaborationDropValue
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Passing a wrapped value" =>

:::moduleDocs (fingerprint := "1583570921544720973")
:::

A value argument and a wrapping of it are strings alike, are located alike, with the same origins once erased, are checked alike, and are read late from the same places, erased. So passing a wrapping tracks passing the argument, with the places each is read from the same once erased, and the same marks.

:::readable MojoGrimoire.Check.TypeCleanup.Tracks.toSame MojoGrimoire.Check.TypeCleanup.DropBelow.mono MojoGrimoire.Check.TypeCleanup.tracks_throwBind (fingerprint := "6563767867843461079")
A check tracks another when it agrees with a check that tracks it. The induction holds below any smaller measure. Two checks that start by failing track each other.
:::

:::readable MojoGrimoire.Check.TypeCleanup.strOverload MojoGrimoire.Check.TypeCleanup.passExprArg_eq MojoGrimoire.Check.TypeCleanup.strOverload_wraps MojoGrimoire.Check.TypeCleanup.Wraps.value (fingerprint := "9320175013845479483")
*Definition: a string passed to an overload.* A string passed to an overload fits none. A wrapping is such a string exactly where the argument is, and a wrapping of an argument that is neither a place nor a list literal is neither.
:::

:::readable MojoGrimoire.Check.TypeCleanup.tracks_passExprArg (fingerprint := "12227756136451271527")
Passing a value argument tracks at a wrapping of it when the two are strings alike, are located alike, their checks and their checks of a transfer passed `mut` track, and they are read late from the same places, erased: a located value is checked by reference and passes its origins, and any other is checked as a value, then read late.
:::

:::readable MojoGrimoire.Check.TypeCleanup.mutableTransfer_other MojoGrimoire.Check.TypeCleanup.tracks_mutableTransfer MojoGrimoire.Check.TypeCleanup.valueArg_tracks (fingerprint := "4301982134410103633")
Only a transfer is checked further when passed `mut`, and its wrapping is a transfer of a wrapping of its place, which has an origin of its own and may change exactly where the place does. So a value argument, neither a place nor a list literal, tracks a wrapping of it.
:::
