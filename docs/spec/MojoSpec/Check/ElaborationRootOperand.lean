import VersoManual
import MojoGrimoire.Check.ElaborationRootOperand
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Last-use copies and unary operations" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.RootCleanup.unary_rechecks MojoGrimoire.Check.RootCleanup.unary_root_rechecks
When the unary operation on its rewritten operand succeeds, validation also accepts the last-use destructions selected for that expression if its whole roots are distinct and readable. For an ordinary variable operand, its own slot is the only possible direct release.
:::

:::readable MojoGrimoire.Check.RootCleanup.copy_root_rechecks MojoGrimoire.Check.RootCleanup.accepted_copy_rechecks
An explicit copy of an ordinary owned variable that succeeds on a reachable flow path also succeeds with its actual last-use destructions and gives the same type. This requires a distinct list of owned slots and a variable that denotes its own whole slot. Fields previously recorded as held or touched require no extra restriction.
:::

:::readable MojoGrimoire.Check.RootCleanup.mem_copy_drops MojoGrimoire.Check.RootCleanup.discard_copy MojoGrimoire.Check.RootCleanup.checked_discard_copy
A statement that discards a copy ends the copied variable exactly when it is owned and has no later use. The release occurs within the copy, so there is no second release at the statement boundary. A valid single-statement block therefore remains valid with precisely these releases.
:::

```pins
MojoGrimoire.Check.RootCleanup.unary_rechecks 6384622246022364005

MojoGrimoire.Check.RootCleanup.unary_root_rechecks 12596867255095655563

MojoGrimoire.Check.RootCleanup.copy_root_rechecks 17376597222626819355

MojoGrimoire.Check.RootCleanup.accepted_copy_rechecks 16114014701702254217

MojoGrimoire.Check.RootCleanup.mem_copy_drops 14523534343305704453

MojoGrimoire.Check.RootCleanup.discard_copy 153863945103023768

MojoGrimoire.Check.RootCleanup.checked_discard_copy 6510699629427530000
```
