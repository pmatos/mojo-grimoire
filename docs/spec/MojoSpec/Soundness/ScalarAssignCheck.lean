import VersoManual
import MojoGrimoire.Soundness.ScalarAssignCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checking a whole scalar assignment" =>

:::moduleDocs (fingerprint := "13921155150513427674")
:::

At an assignment, writing a scalar variable replaces its whole value and makes the destination definitely initialized. The assignment is valid in either phase of validation, whether or not it is reachable.

:::readable MojoGrimoire.Soundness.ScalarAssign.forIn_yield MojoGrimoire.Soundness.ScalarAssign.invalidatedBy_owned MojoGrimoire.Soundness.ScalarAssign.recordOwned (fingerprint := "1755822020078333928")
In a frame of scalars, each owned or read-only, writing a scalar root records one change at that root, and the sets of invalidated references are preserved.
:::

:::readable MojoGrimoire.Soundness.ScalarAssign.wholeFilter MojoGrimoire.Soundness.ScalarAssign.wholeInit MojoGrimoire.Soundness.ScalarAssign.wholeHeld (fingerprint := "322519734158445385")
A root write covers every path of the old variable. The new value is definitely initialized and the cell is no longer known to be empty.
:::

:::readable MojoGrimoire.Soundness.ScalarAssign.assignmentValue MojoGrimoire.Soundness.ScalarAssign.builtInPrefix MojoGrimoire.Soundness.ScalarAssign.scalarConstructed MojoGrimoire.Soundness.ScalarAssign.partEndReads (fingerprint := "2646658574584736983")
In an assignment, in either phase of validation and whether or not it is reachable, the right operand must have the existing variable’s type. The check for a built-in name can reject an unbound destination. In a program of scalar functions, a scalar right operand introduces no in-place construction, and a successful check for ending the old value preserves the frame.
:::

:::readable MojoGrimoire.Soundness.ScalarAssign.assignedSource (fingerprint := "11237274880401643844")
A valid assignment writes an owned variable. It fills the innermost matching binding while preserving its name, type and access mode. The root write is appended to the change history. All other validation facts are preserved.
:::

:::readable MojoGrimoire.Soundness.checkedScalarAssign (fingerprint := "14714951173640127508")
A valid assignment, in either phase of validation, whether or not it is reachable, identifies the destination as its effect and preserves the phase, the mode of validation and reachability. Where ownership is validated, in a frame that agrees with the store, it writes a value of the declared type or exhausts a budget.
:::
