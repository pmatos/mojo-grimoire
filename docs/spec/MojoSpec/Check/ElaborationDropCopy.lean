import VersoManual
import MojoGrimoire.Check.ElaborationDropCopy
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "A wrapped explicit copy" =>

:::moduleDocs
:::

An explicit copy looks up the type of its place without inspecting
the indices. A wrapping leaves this lookup unchanged, including a failed
lookup, which leaves the error to the usual place checks.

:::readable MojoGrimoire.Check.TypeCleanup.typePhaseOf MojoGrimoire.Check.TypeCleanup.inTypePhase_run MojoGrimoire.Check.TypeCleanup.Start.typePhase
*Definition: the type-phase state.* A check run in the type phase runs from the state with the type phase and no check of every kind, and returns to the phase it was in. A start in that state is a start for the same releases.
:::

:::readable MojoGrimoire.Check.TypeCleanup.tracks_noneCopy
An explicit copy of a place of type `None` fails both with and without
a wrapping. A type error in the indices can change which error comes
first. Every other type passes this test without changing the state.
:::

:::readable MojoGrimoire.Check.TypeCleanup.readPlace_tracks MojoGrimoire.Check.TypeCleanup.copy_step
Reading a place by reference tracks itself at a wrapping of it. An explicit copy, wrapped or not, tracks its source when the induction holds below its measure, the wrapping's pre group is empty, and the releases are destructible.
:::

```pins
MojoGrimoire.Check.TypeCleanup.typePhaseOf 1814689038991010065

MojoGrimoire.Check.TypeCleanup.inTypePhase_run 6796017098113852942

MojoGrimoire.Check.TypeCleanup.Start.typePhase 10669003978780743463

MojoGrimoire.Check.TypeCleanup.tracks_noneCopy 8289531519020490849

MojoGrimoire.Check.TypeCleanup.readPlace_tracks 4056411480171169695

MojoGrimoire.Check.TypeCleanup.copy_step 4706007187672378819
```
