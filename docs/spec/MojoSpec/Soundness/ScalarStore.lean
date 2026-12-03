import VersoManual
import MojoGrimoire.Soundness.ScalarStore
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Assignments to scalar storage" =>

:::moduleDocs (fingerprint := "17316349494486125965")
:::

:::readable MojoGrimoire.Soundness.setVar_names MojoGrimoire.Soundness.ScalarFrame.writeOther MojoGrimoire.Soundness.ScalarFrame.write (fingerprint := "12267216025108677193")
Replacing the checker’s first binding of a name leaves the names in scope unchanged. Updating its root in the store changes only that cell. The new value must satisfy the new binding’s type and initialization facts.
:::

:::readable MojoGrimoire.Soundness.inspectRoot MojoGrimoire.Soundness.writeRoot (fingerprint := "11565162870770189791")
Inspection of an allocated root succeeds even when it contains a blank. Writing that root replaces the value at its index in the store.
:::
