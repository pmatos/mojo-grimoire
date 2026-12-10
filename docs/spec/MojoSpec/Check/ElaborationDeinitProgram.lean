import VersoManual
import MojoGrimoire.Check.ElaborationDeinitProgram
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Rechecking programs with pass-only destructors" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.ReceiverPreservation.DeinitPassProgram
Consider programs whose free functions and methods are those of programs with managed parameters, whose initializers are implicit, and whose destructors are implicit or consist of any number of `pass` statements.
:::

:::readable MojoGrimoire.Check.ReceiverPreservation.deinit_selection MojoGrimoire.Check.ReceiverPreservation.deinit_fold_bodies
Each declaration of such a valid program gives the same verdict in the explicit program, destructors included, and the same holds when validating folded conditions.
:::

:::readable MojoGrimoire.Check.ReceiverPreservation.checkElaborated_deinitPassProgram MojoGrimoire.Check.ReceiverPreservation.checkedSource_rechecks_deinits
For every valid source program of this form, directly validating the explicit program succeeds, including the destruction of each field of a destructor's receiver that needs destruction.
:::

```pins
MojoGrimoire.Check.ReceiverPreservation.DeinitPassProgram 3769394259896272102

MojoGrimoire.Check.ReceiverPreservation.deinit_selection 8816787573872062529

MojoGrimoire.Check.ReceiverPreservation.deinit_fold_bodies 7531734810153291863

MojoGrimoire.Check.ReceiverPreservation.checkElaborated_deinitPassProgram 1487687968489341671

MojoGrimoire.Check.ReceiverPreservation.checkedSource_rechecks_deinits 10028757531776765948
```
