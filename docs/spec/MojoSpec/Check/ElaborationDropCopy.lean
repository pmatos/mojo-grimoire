import VersoManual
import MojoGrimoire.Check.ElaborationDropCopy
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "A wrapped explicit copy" =>

:::moduleDocs
:::

Before it reads a place, an explicit copy types the place in the type phase and rejects a copy of `None`, but a failure of that typing is taken for a type that is not `None`. The typing of a wrapping fails where the source typing fails, so the probe finds the same type in both, a failure included.

:::readable MojoGrimoire.Check.TypeCleanup.typePhaseOf MojoGrimoire.Check.TypeCleanup.inTypePhase_run MojoGrimoire.Check.TypeCleanup.Start.typePhase
*Definition: the type-phase state.* A check run in the type phase runs from the state with the type phase and no check of every kind, and returns to the phase it was in. A start in that state is a start for the same releases.
:::

:::readable MojoGrimoire.Check.TypeCleanup.copyProbe MojoGrimoire.Check.TypeCleanup.probe_run MojoGrimoire.Check.TypeCleanup.probe_wraps
*Definition: the probe of a copy.* The probe of a copy types the place and gives its type, or `unknown` when typing fails; it never fails. At a place and a wrapping of it, from a start, it gives the same type when the induction holds below the place's measure.
:::

:::readable MojoGrimoire.Check.TypeCleanup.noneCopy_run MojoGrimoire.Check.TypeCleanup.tracks_noneCopy
The check that a copy is not of `None` or of a function value rejects exactly when the probe gives a type with no attributes, and otherwise leaves the state as it was. So it tracks at a wrapping of the place.
:::

:::readable MojoGrimoire.Check.TypeCleanup.readPlace_tracks MojoGrimoire.Check.TypeCleanup.copy_step
Reading a place by reference tracks itself at a wrapping of it. An explicit copy, wrapped or not, tracks its source when the induction holds below its measure, the wrapping's pre group is empty, and the releases are destructible.
:::

```pins
MojoGrimoire.Check.TypeCleanup.typePhaseOf 1814689038991010065

MojoGrimoire.Check.TypeCleanup.inTypePhase_run 6796017098113852942

MojoGrimoire.Check.TypeCleanup.Start.typePhase 10669003978780743463

MojoGrimoire.Check.TypeCleanup.copyProbe 9841773109987638335

MojoGrimoire.Check.TypeCleanup.probe_run 2154329138239861607

MojoGrimoire.Check.TypeCleanup.probe_wraps 11182466032515786966

MojoGrimoire.Check.TypeCleanup.noneCopy_run 17243023297414324613

MojoGrimoire.Check.TypeCleanup.tracks_noneCopy 3489006737264337238

MojoGrimoire.Check.TypeCleanup.readPlace_tracks 4056411480171169695

MojoGrimoire.Check.TypeCleanup.copy_step 4706007187672378819
```
