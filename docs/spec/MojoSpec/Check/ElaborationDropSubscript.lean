import VersoManual
import MojoGrimoire.Check.ElaborationDropSubscript
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checking a wrapped index" =>

:::moduleDocs (fingerprint := "12418151689623876422")
:::

The check of an index runs in a state with its own setting of temporary origins, and restores it, so it is tracked when its body is. An index of a list or an array that is no place, list literal or string is checked as a value whose implicit copy comes last, and a failure there always fails again. A second wrapper around an index releases its places once the index is checked: an empty inner wrapper checks as the operation it wraps, a binary operation included, and the releases keep the shape.

:::readable MojoGrimoire.Check.TypeCleanup.indexStateOf MojoGrimoire.Check.TypeCleanup.inIndex_run MojoGrimoire.Check.TypeCleanup.Start.index MojoGrimoire.Check.TypeCleanup.tracks_inIndex (fingerprint := "12222591029906596670")
*Definition: the index state.* The check of an index runs from the state whose temporary origins are rejected as strictly as an index's, and restores the setting. A start in that state is a start for the same releases, and the check is tracked when its body is.
:::

:::readable MojoGrimoire.Check.TypeCleanup.tracks_expect MojoGrimoire.Check.TypeCleanup.tracks_expectArg (fingerprint := "1699115615664585671")
The check that a type is the expected one, as a value or as an argument, tracks itself.
:::

:::readable MojoGrimoire.Check.TypeCleanup.copyLast_ok MojoGrimoire.Check.TypeCleanup.copyLast_fails MojoGrimoire.Check.TypeCleanup.tracks_resultCopyLast (fingerprint := "14142401777176807400")
A value whose implicit copy comes last succeeds as its misfit check does once the value is checked, and fails whenever the value's check fails. So it is tracked when the value's check is.
:::

:::readable MojoGrimoire.Check.TypeCleanup.cleanup_empty MojoGrimoire.Check.TypeCleanup.inner_empty MojoGrimoire.Check.TypeCleanup.released_eq MojoGrimoire.Check.TypeCleanup.tracks_released (fingerprint := "4269873066766807856")
Releases of nothing change nothing, so an empty wrapper checks as the operation it wraps, a binary operation included. An index in a second wrapper is checked, then its releases run, and in a quiet state outside instantiation they keep the shape when the places are destructible.
:::
