import VersoManual
import MojoGrimoire.Soundness.ScalarAssignCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checking a whole scalar assignment" =>

:::moduleDocs (fingerprint := "16548026046158472845")
:::

At an assignment, writing a scalar variable replaces its whole value and makes the destination definitely initialized. The assignment is valid in either phase of validation, whether or not it is reachable.

:::readable MojoGrimoire.Soundness.ScalarAssign.wholeFilter MojoGrimoire.Soundness.ScalarAssign.wholeInit MojoGrimoire.Soundness.ScalarAssign.wholeHeld (fingerprint := "322519734158445385")
A root write covers every path of the old variable. The new value is definitely initialized and the cell is no longer known to be empty.
:::

:::readable MojoGrimoire.Soundness.ScalarAssign.assignmentValue MojoGrimoire.Soundness.ScalarAssign.builtInPrefix MojoGrimoire.Soundness.ScalarAssign.scalarConstructed MojoGrimoire.Soundness.ScalarAssign.partEndReads (fingerprint := "9810233924056202172")
In an assignment, in either phase of validation and whether or not it is reachable, the right operand must have the existing variable’s type. The check for a built-in name can reject an unbound destination. In a program of the fragment of list locals, a scalar right operand introduces no in-place construction, and a successful check for ending the old value preserves the frame. The right operand avoids the function's list variables, and the program declares no function named `len` when there are any.
:::

:::readable MojoGrimoire.Soundness.ScalarAssign.assignedSource (fingerprint := "9909451020922357987")
A valid assignment of a right operand that avoids the function's list variables writes an owned variable or a `mut` parameter. It fills the innermost matching binding while preserving its name, type and access mode. The root write is appended to the change history, after the changes its value records. All other validation facts are preserved.
:::

:::readable MojoGrimoire.Soundness.checkedScalarAssign (fingerprint := "16679256210748111676")
A valid assignment of a right operand that avoids the function's list variables, in either phase of validation, whether or not it is reachable, identifies the destination as its effect and preserves the phase, the mode of validation and reachability. Where ownership is validated, in a frame that agrees with the store, it writes a value of the declared type or exhausts a budget.
:::
