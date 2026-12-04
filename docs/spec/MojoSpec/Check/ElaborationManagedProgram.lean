import VersoManual
import MojoGrimoire.Check.ElaborationManagedProgram
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Rechecking programs with managed parameters" =>

:::moduleDocs (fingerprint := "12501524885511716355")
:::

:::readable MojoGrimoire.Check.ManagedProgramPreservation.PassFunction MojoGrimoire.Check.ManagedProgramPreservation.PassProgram (fingerprint := "9917699170220230933")
Consider programs whose free functions and methods return by value (including `None`), take ordinary parameters, and contain any number of `pass` statements. Their structs may have fields and methods, with no explicit initializer or destructor. The number of declarations, parameter and field types, and recorded declaration order are unrestricted.
:::

:::readable MojoGrimoire.Check.ManagedProgramPreservation.EqualBodies MojoGrimoire.Check.ManagedProgramPreservation.selection MojoGrimoire.Check.ManagedProgramPreservation.fold_bodies (fingerprint := "5322101998083674708")
Each selected ordinary declaration gives the same type, missing-return and ownership verdict in the explicit program. Owned arguments that require destruction end in reverse parameter order, and borrowed or mutable arguments remain available to the caller. The same correspondence holds when validating folded conditions.
:::

:::readable MojoGrimoire.Check.ManagedProgramPreservation.checkElaborated_passProgram MojoGrimoire.Check.ManagedProgramPreservation.checkedSource_rechecks (fingerprint := "11991950588055174042")
For every accepted source program of this form, directly validating the program with its ownership operations made explicit succeeds. The statement applies to the actual generated result and places no bound on the number of inserted strict destructions.
:::
