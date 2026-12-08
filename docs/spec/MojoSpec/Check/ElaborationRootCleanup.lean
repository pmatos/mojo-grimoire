import VersoManual
import MojoGrimoire.Check.ElaborationRootCleanup
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Ending an ordered list of owned variables" =>

:::moduleDocs (fingerprint := "2972710197432764661")
:::

:::readable MojoGrimoire.Check.RootCleanup.end_cons_owned MojoGrimoire.Check.RootCleanup.Ready MojoGrimoire.Check.RootCleanup.Consumed MojoGrimoire.Check.RootCleanup.visible_other MojoGrimoire.Check.RootCleanup.end_roots (fingerprint := "13717174641849235053")
When a list names distinct readable owned variables, ending them in order succeeds during type or flow validation. Each selected variable becomes empty with a single whole-value move. Every other variable keeps its position and contents, including any earlier binding of the same name.
:::

:::readable MojoGrimoire.Check.RootCleanup.Available MojoGrimoire.Check.RootCleanup.Available.filter MojoGrimoire.Check.RootCleanup.Available.partition MojoGrimoire.Check.RootCleanup.Available.append_subset (fingerprint := "10700175798547556285")
A list of distinct readable variables can be filtered. Splitting it into selected parameters and remaining variables, then retaining only some of the latter, preserves availability and prevents an item from ending twice.
:::

:::readable MojoGrimoire.Check.RootCleanup.Consumed.phase MojoGrimoire.Check.RootCleanup.Consumed.keeps MojoGrimoire.Check.RootCleanup.Consumed.append (fingerprint := "8068513792241461077")
Consecutive destructions compose in program order. They retain the current validation phase and the complete binding of every variable whose name is absent from the schedule.
:::
