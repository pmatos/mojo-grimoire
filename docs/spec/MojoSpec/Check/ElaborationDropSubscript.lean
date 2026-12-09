import VersoManual
import MojoGrimoire.Check.ElaborationDropSubscript
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checking a wrapped index" =>

:::moduleDocs
:::

The check of an index runs in a state with its own setting of temporary origins, and restores it, so it is tracked when its body is. An index of a list or an array that is no place, list literal or string is checked as a value whose implicit copy comes last, and a failure there always fails again. A second wrapper around an index releases its places once the index is checked: an empty inner wrapper checks as the operation it wraps, a binary operation included, and the releases keep the shape.

:::readable MojoGrimoire.Check.TypeCleanup.indexStateOf MojoGrimoire.Check.TypeCleanup.inIndex_run MojoGrimoire.Check.TypeCleanup.Start.index MojoGrimoire.Check.TypeCleanup.tracks_inIndex
*Definition: the index state.* The check of an index runs from the state whose temporary origins are rejected as strictly as an index's, and restores the setting. A start in that state is a start for the same releases, and the check is tracked when its body is.
:::

:::readable MojoGrimoire.Check.TypeCleanup.tracks_expect MojoGrimoire.Check.TypeCleanup.tracks_expectArg
The check that a type is the expected one, as a value or as an argument, tracks itself.
:::

:::readable MojoGrimoire.Check.TypeCleanup.copyLast_ok MojoGrimoire.Check.TypeCleanup.copyLast_fails MojoGrimoire.Check.TypeCleanup.tracks_resultCopyLast
A value whose implicit copy comes last succeeds as its misfit check does once the value is checked, and fails whenever the value's check fails. So it is tracked when the value's check is.
:::

:::readable MojoGrimoire.Check.TypeCleanup.cleanup_empty MojoGrimoire.Check.TypeCleanup.inner_empty MojoGrimoire.Check.TypeCleanup.released_eq MojoGrimoire.Check.TypeCleanup.tracks_released
Releases of nothing change nothing, so an empty wrapper checks as the operation it wraps, a binary operation included. An index in a second wrapper is checked, then its releases run, and in a quiet state outside instantiation they keep the shape when the places are destructible.
:::

```pins
MojoGrimoire.Check.TypeCleanup.indexStateOf 11607428179453383491

MojoGrimoire.Check.TypeCleanup.inIndex_run 17116226737823363121

MojoGrimoire.Check.TypeCleanup.Start.index 9569150520549870400

MojoGrimoire.Check.TypeCleanup.tracks_inIndex 5845309368881959903

MojoGrimoire.Check.TypeCleanup.tracks_expect 12337550182217969426

MojoGrimoire.Check.TypeCleanup.tracks_expectArg 886139774364396758

MojoGrimoire.Check.TypeCleanup.copyLast_ok 8178218874032589057

MojoGrimoire.Check.TypeCleanup.copyLast_fails 5763319390367601152

MojoGrimoire.Check.TypeCleanup.tracks_resultCopyLast 9487595453557732229

MojoGrimoire.Check.TypeCleanup.cleanup_empty 1567066391162991722

MojoGrimoire.Check.TypeCleanup.inner_empty 2828902540404630007

MojoGrimoire.Check.TypeCleanup.released_eq 17550173262137009283

MojoGrimoire.Check.TypeCleanup.tracks_released 17654053632439133141
```
