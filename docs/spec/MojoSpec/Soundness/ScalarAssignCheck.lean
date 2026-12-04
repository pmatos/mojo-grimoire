import VersoManual
import MojoGrimoire.Soundness.ScalarAssignCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checking a whole scalar assignment" =>

:::moduleDocs (fingerprint := "11396591405086487885")
:::

At a reachable assignment, writing a scalar variable replaces its whole value and makes the destination definitely initialized.

:::readable MojoGrimoire.Soundness.ScalarAssign.forIn_yield MojoGrimoire.Soundness.ScalarAssign.invalidatedBy_owned MojoGrimoire.Soundness.ScalarAssign.recordOwned (fingerprint := "4828844477730885140")
Writing a scalar root records one change at that root. In a frame of owned scalars, the sets of invalidated references are preserved.
:::

:::readable MojoGrimoire.Soundness.ScalarAssign.wholeFilter MojoGrimoire.Soundness.ScalarAssign.wholeInit MojoGrimoire.Soundness.ScalarAssign.wholeHeld (fingerprint := "322519734158445385")
A root write covers every path of the old variable. The new value is definitely initialized and the cell is no longer known to be empty.
:::

:::readable MojoGrimoire.Soundness.ScalarAssign.assignmentValue MojoGrimoire.Soundness.ScalarAssign.builtInPrefix MojoGrimoire.Soundness.ScalarAssign.scalarConstructed MojoGrimoire.Soundness.ScalarAssign.partEndReads (fingerprint := "13244369300486655181")
In a reachable assignment, the right operand must have the existing variable’s type. The check for a built-in name can reject an unbound destination. A scalar right operand introduces no in-place construction, and a successful check for ending the old value preserves the frame.
:::

:::readable MojoGrimoire.Soundness.ScalarAssign.assignedSource (fingerprint := "11986733524104934833")
A reachable assignment fills the innermost matching binding while preserving its name, type and access mode. The root write is appended to the change history. All other validation facts are preserved.
:::

:::readable MojoGrimoire.Soundness.checkedScalarAssign (fingerprint := "9635705751628431560")
In a reachable frame that agrees with the store, a valid assignment writes a value of the declared type or exhausts a budget. Its effect identifies the destination. The current phase and reachability are preserved.
:::
