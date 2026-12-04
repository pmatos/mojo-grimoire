import VersoManual
import MojoGrimoire.Check.ElaborationRootOperand
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Last-use copies and unary operations" =>

:::moduleDocs (fingerprint := "16064272410796602273")
:::

:::readable MojoGrimoire.Check.RootCleanup.unary_rechecks MojoGrimoire.Check.RootCleanup.unary_root_rechecks (fingerprint := "11206346365358042689")
When the unary operation on its rewritten operand succeeds, validation also accepts the last-use destructions selected for that expression if its whole roots are distinct and readable. For an ordinary variable operand, its own slot is the only possible direct release.
:::

:::readable MojoGrimoire.Check.RootCleanup.copy_root_rechecks MojoGrimoire.Check.RootCleanup.accepted_copy_rechecks (fingerprint := "8919907601486083885")
An explicit copy of an ordinary owned variable that succeeds on a reachable flow path also succeeds with its actual last-use destructions and gives the same type. This requires a distinct list of owned slots and a variable that denotes its own whole slot. Fields previously recorded as held or touched require no extra restriction.
:::

:::readable MojoGrimoire.Check.RootCleanup.mem_copy_drops MojoGrimoire.Check.RootCleanup.discard_copy MojoGrimoire.Check.RootCleanup.checked_discard_copy (fingerprint := "1087319402011609657")
A statement that discards a copy ends the copied variable exactly when it is owned and has no later use. The release occurs within the copy, so there is no second release at the statement boundary. A valid single-statement block therefore remains valid with precisely these releases.
:::
