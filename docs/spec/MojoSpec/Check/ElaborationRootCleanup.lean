import VersoManual
import MojoGrimoire.Check.ElaborationRootCleanup
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Ending an ordered list of owned variables" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.RootCleanup.end_cons_owned MojoGrimoire.Check.RootCleanup.Ready MojoGrimoire.Check.RootCleanup.Consumed MojoGrimoire.Check.RootCleanup.visible_other MojoGrimoire.Check.RootCleanup.end_roots
When a list names distinct readable owned variables, ending them in order succeeds during type or flow validation. Each selected variable becomes empty with a single whole-value move. Every other variable keeps its position and contents, including any earlier binding of the same name.
:::

:::readable MojoGrimoire.Check.RootCleanup.Available MojoGrimoire.Check.RootCleanup.Available.filter MojoGrimoire.Check.RootCleanup.Available.partition MojoGrimoire.Check.RootCleanup.Available.append_subset
A list of distinct readable variables can be filtered. Splitting it into selected parameters and remaining variables, then retaining only some of the latter, preserves availability and prevents an item from ending twice.
:::

:::readable MojoGrimoire.Check.RootCleanup.Consumed.phase MojoGrimoire.Check.RootCleanup.Consumed.keeps MojoGrimoire.Check.RootCleanup.Consumed.append
Consecutive destructions compose in program order. They retain the current validation phase and the complete binding of every variable whose name is absent from the schedule.
:::

```pins
MojoGrimoire.Check.RootCleanup.end_cons_owned 11171931521952274718

MojoGrimoire.Check.RootCleanup.Ready 6513029757109094272

MojoGrimoire.Check.RootCleanup.Consumed 10549721754454036709

MojoGrimoire.Check.RootCleanup.visible_other 1270540896289465749

MojoGrimoire.Check.RootCleanup.end_roots 3563005173157932452

MojoGrimoire.Check.RootCleanup.Available 12552394540402398559

MojoGrimoire.Check.RootCleanup.Available.filter 10265185684423836071

MojoGrimoire.Check.RootCleanup.Available.partition 5547829401438059080

MojoGrimoire.Check.RootCleanup.Available.append_subset 4423502458172270278

MojoGrimoire.Check.RootCleanup.Consumed.phase 12858908222488825302

MojoGrimoire.Check.RootCleanup.Consumed.keeps 14674299958908634286

MojoGrimoire.Check.RootCleanup.Consumed.append 2644940230221311129
```
