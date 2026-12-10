import VersoManual
import MojoGrimoire.Soundness.ScalarStore
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Assignments to scalar storage" =>

:::moduleDocs (fingerprint := "2789450465370094099")
:::

An assignment replaces the contents of the root belonging to its target variable. A variable that may change shares its cell with no other variable that is no reference, so the others keep their values; a reference into the cell sees the new value, of the same type.

:::readable MojoGrimoire.Soundness.setVar_names MojoGrimoire.Soundness.mem_setVar MojoGrimoire.Soundness.ScalarFrame.same_name MojoGrimoire.Soundness.setVar_aligned MojoGrimoire.Soundness.ScalarFrame.write MojoGrimoire.Soundness.ScalarFrame.writeVar (fingerprint := "543467531755343175")
Replacing the innermost state of a name preserves the names in scope. When no two variables share a name, each variable after the update is the new state, or a variable of another name that was there before. Two variables of a frame of the same name are the same. Replacing the innermost state of a name with a state of the same type and access keeps the names, types and access of the variables. Writing the cell that the name finds, of a variable that may change, with a value that agrees with the new state of the same type and access, preserves the frame for the updated variables; so does writing the cell of a variable of the frame that may change, with a new state of the same name, type and access.
:::

:::readable MojoGrimoire.Soundness.inspectRoot MojoGrimoire.Soundness.writeRoot (fingerprint := "228871997426430559")
Inspection of an allocated root succeeds even when it contains a blank. Writing that root replaces the value at its index in the store.
:::
