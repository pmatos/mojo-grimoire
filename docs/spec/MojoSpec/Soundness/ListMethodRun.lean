import VersoManual
import MojoGrimoire.Soundness.ListMethodRun
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Results of list changes" =>

:::moduleDocs
:::

The result of a scalar list method can be kept or discarded. In either case the receiver retains its binding and type.

:::readable MojoGrimoire.Soundness.ListMutation MojoGrimoire.Soundness.ListMutation.noConv MojoGrimoire.Soundness.ListMutation.eval MojoGrimoire.Soundness.ListMutation.value
A typed list change uses an initialized, writable scalar list that is no reference. A kept result has the specified type, which no function type converts to, and the surrounding local frame is preserved.
:::

:::readable MojoGrimoire.Soundness.ListMutation.exec MojoGrimoire.Soundness.RunsStmt.listMutation
As a statement the change discards the result. The list and the scalar operands may change their own cells while the other names remain in scope.
:::

```pins
MojoGrimoire.Soundness.ListMutation 15565055649949888060

MojoGrimoire.Soundness.ListMutation.eval 7028440267379839679

MojoGrimoire.Soundness.ListMutation.value 5293631197897397965

MojoGrimoire.Soundness.ListMutation.exec 13506670192693281241

MojoGrimoire.Soundness.RunsStmt.listMutation 6098224086429957522

MojoGrimoire.Soundness.ListMutation.noConv 2405094257392326522
```
