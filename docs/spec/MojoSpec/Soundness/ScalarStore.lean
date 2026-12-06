import VersoManual
import MojoGrimoire.Soundness.ScalarStore
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Assignments to scalar storage" =>

:::moduleDocs (fingerprint := "12719389879725362334")
:::

An assignment replaces the contents of the root belonging to its target variable.

:::readable MojoGrimoire.Soundness.setVar_names MojoGrimoire.Soundness.mem_setVar MojoGrimoire.Soundness.ScalarFrame.write (fingerprint := "17987510305747140838")
Replacing the innermost state of a name preserves the names in scope. When no two variables share a name, each variable after the update is the new state, or a variable of another name that was there before. Writing the cell that the name finds, with a value that agrees with the new state, preserves the frame for the updated variables.
:::

:::readable MojoGrimoire.Soundness.inspectRoot MojoGrimoire.Soundness.writeRoot (fingerprint := "228871997426430559")
Inspection of an allocated root succeeds even when it contains a blank. Writing that root replaces the value at its index in the store.
:::
