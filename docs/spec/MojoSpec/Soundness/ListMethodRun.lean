import VersoManual
import MojoGrimoire.Soundness.ListMethodRun
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Results of list changes" =>

:::moduleDocs (fingerprint := "16193493136020307635")
:::

The result of a scalar list method can be kept or discarded. In either case the receiver retains its binding and type.

:::readable MojoGrimoire.Soundness.ListReceiver MojoGrimoire.Soundness.ListMutation MojoGrimoire.Soundness.ListMutation.eval MojoGrimoire.Soundness.ListMutation.value (fingerprint := "800804213040756675")
A typed list change uses an initialized scalar list that is no reference. A kept result has the specified type, and the surrounding local frame is preserved.
:::

:::readable MojoGrimoire.Soundness.ListMutation.exec MojoGrimoire.Soundness.RunsStmt.listMutation (fingerprint := "18072075829853702967")
As a statement the change discards the result. The list and the scalar operands may change their own cells while the other names remain in scope.
:::
