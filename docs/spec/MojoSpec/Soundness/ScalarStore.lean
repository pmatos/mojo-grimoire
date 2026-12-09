import VersoManual
import MojoGrimoire.Soundness.ScalarStore
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Assignments to scalar storage" =>

:::moduleDocs
:::

An assignment replaces the contents of the root belonging to its target variable.

:::readable MojoGrimoire.Soundness.setVar_names MojoGrimoire.Soundness.mem_setVar MojoGrimoire.Soundness.ScalarFrame.write
Replacing the innermost state of a name preserves the names in scope. When no two variables share a name, each variable after the update is the new state, or a variable of another name that was there before. Writing the cell that the name finds, with a value that agrees with the new state, preserves the frame for the updated variables.
:::

:::readable MojoGrimoire.Soundness.inspectRoot MojoGrimoire.Soundness.writeRoot
Inspection of an allocated root succeeds even when it contains a blank. Writing that root replaces the value at its index in the store.
:::

```pins
MojoGrimoire.Soundness.setVar_names 12193743759495037498

MojoGrimoire.Soundness.mem_setVar 15800467588080570042

MojoGrimoire.Soundness.ScalarFrame.write 7951194980356866683

MojoGrimoire.Soundness.inspectRoot 10223291342947905182

MojoGrimoire.Soundness.writeRoot 6884673489967350594
```
