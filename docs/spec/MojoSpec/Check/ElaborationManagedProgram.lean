import VersoManual
import MojoGrimoire.Check.ElaborationManagedProgram
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Rechecking programs with managed parameters" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.ManagedProgramPreservation.PassFunction MojoGrimoire.Check.ManagedProgramPreservation.PassProgram
Consider programs whose free functions and methods return by value (including `None`), take ordinary parameters, and contain any number of `pass` statements. Their structs may have fields and methods, with no explicit initializer or destructor. The number of declarations, parameter and field types, and recorded declaration order are unrestricted.
:::

:::readable MojoGrimoire.Check.ManagedProgramPreservation.EqualBodies MojoGrimoire.Check.ManagedProgramPreservation.selection MojoGrimoire.Check.ManagedProgramPreservation.fold_bodies
Each selected ordinary declaration gives the same type, missing-return and ownership verdict in the explicit program. Owned arguments that require destruction end in reverse parameter order, and borrowed or mutable arguments remain available to the caller. The same correspondence holds when validating folded conditions.
:::

:::readable MojoGrimoire.Check.ManagedProgramPreservation.checkElaborated_passProgram MojoGrimoire.Check.ManagedProgramPreservation.checkedSource_rechecks
For every accepted source program of this form, directly validating the program with its ownership operations made explicit succeeds. The statement applies to the actual generated result and places no bound on the number of inserted strict destructions.
:::

```pins
MojoGrimoire.Check.ManagedProgramPreservation.PassFunction 3099959863178482641

MojoGrimoire.Check.ManagedProgramPreservation.PassProgram 16098709477172124579

MojoGrimoire.Check.ManagedProgramPreservation.EqualBodies 14999155872956269004

MojoGrimoire.Check.ManagedProgramPreservation.selection 14926886086240529643

MojoGrimoire.Check.ManagedProgramPreservation.fold_bodies 18142389076631992752

MojoGrimoire.Check.ManagedProgramPreservation.checkElaborated_passProgram 3992736629300934128

MojoGrimoire.Check.ManagedProgramPreservation.checkedSource_rechecks 6962527864228421673
```
