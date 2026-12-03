import VersoManual
import MojoGrimoire.Soundness.ScalarAssignCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checking a whole scalar assignment" =>

:::moduleDocs (fingerprint := "9175506682368721366")
:::

:::readable MojoGrimoire.Soundness.ScalarAssign.forIn_yield MojoGrimoire.Soundness.ScalarAssign.invalidatedBy_owned MojoGrimoire.Soundness.ScalarAssign.recordOwned (fingerprint := "4828844477730885140")
Writing a whole variable in a frame of owned scalars records one change at its root. The scan for invalidated aliases preserves its accumulator at each owned binding, so the existing invalidation lists are preserved.
:::

:::readable MojoGrimoire.Soundness.ScalarAssign.wholeFilter MojoGrimoire.Soundness.ScalarAssign.wholeInit MojoGrimoire.Soundness.ScalarAssign.wholeHeld (fingerprint := "322519734158445385")
A root write covers every path of the old variable. The new value is definitely initialized and the cell is no longer known to be empty.
:::

:::readable MojoGrimoire.Soundness.ScalarAssign.assignmentValue MojoGrimoire.Soundness.ScalarAssign.builtInPrefix MojoGrimoire.Soundness.ScalarAssign.scalarConstructed MojoGrimoire.Soundness.ScalarAssign.partEndReads (fingerprint := "17505319898082654810")
A successful assignment checks the right operand at the existing variable's type. The check for a built-in name can reject an unbound destination. A scalar right operand introduces no in-place construction, and a successful check for ending the old value preserves the frame.
:::

:::readable MojoGrimoire.Soundness.ScalarAssign.assignedSource (fingerprint := "4855402366679290069")
The checker replaces its first binding for the destination with a filled binding of the same name, type and access. It appends the whole-place write to the change history and preserves the remaining checker state.
:::

:::readable MojoGrimoire.Soundness.checkedScalarAssign (fingerprint := "3325083654631361504")
Under an agreeing scalar frame, an accepted assignment writes a value of the destination's declared type or exhausts a budget. The flow certificate records the write at that name. Checking preserves the current phase and reachability.
:::
