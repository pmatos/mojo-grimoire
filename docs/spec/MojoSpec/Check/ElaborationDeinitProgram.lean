import VersoManual
import MojoGrimoire.Check.ElaborationDeinitProgram
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Rechecking programs with pass-only destructors" =>

:::moduleDocs (fingerprint := "17578693526840201355")
:::

:::readable MojoGrimoire.Check.ReceiverPreservation.DeinitPassProgram (fingerprint := "3769394259896272102")
Consider programs whose free functions and methods are those of programs with managed parameters, whose initializers are implicit, and whose destructors are implicit or consist of any number of `pass` statements.
:::

:::readable MojoGrimoire.Check.ReceiverPreservation.deinit_selection MojoGrimoire.Check.ReceiverPreservation.deinit_fold_bodies (fingerprint := "12016921628601710785")
Each declaration of such a valid program gives the same verdict in the explicit program, destructors included, and the same holds when validating folded conditions.
:::

:::readable MojoGrimoire.Check.ReceiverPreservation.checkElaborated_deinitPassProgram MojoGrimoire.Check.ReceiverPreservation.checkedSource_rechecks_deinits (fingerprint := "16443725914789993564")
For every valid source program of this form, directly validating the explicit program succeeds, including the destruction of each field of a destructor's receiver that needs destruction.
:::
