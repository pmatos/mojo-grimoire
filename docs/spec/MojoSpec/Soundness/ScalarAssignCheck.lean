import VersoManual
import MojoGrimoire.Soundness.ScalarAssignCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checking a whole scalar assignment" =>

:::moduleDocs (fingerprint := "913231766110325580")
:::

At an assignment, writing a scalar variable replaces its whole value and makes the destination definitely initialized. The assignment is valid in either phase of validation, whether or not it is reachable.

:::readable MojoGrimoire.Soundness.ScalarAssign.wholeFilter MojoGrimoire.Soundness.ScalarAssign.wholeInit MojoGrimoire.Soundness.ScalarAssign.wholeHeld (fingerprint := "322519734158445385")
A root write covers every path of the old variable. The new value is definitely initialized and the cell is no longer known to be empty.
:::

:::readable MojoGrimoire.Soundness.ScalarAssign.assignmentValue MojoGrimoire.Soundness.ScalarAssign.builtInPrefix MojoGrimoire.Soundness.ScalarAssign.scalarConstructed MojoGrimoire.Soundness.ScalarAssign.partEndReads (fingerprint := "567892111280808964")
In an assignment, in either phase of validation and whether or not it is reachable, the right operand must have the existing variable’s type. The check for a built-in name can reject an unbound destination. In a program of the fragment of list locals, a scalar right operand none of whose calls runs code of a struct introduces no in-place construction, and a successful check for ending the old value preserves the frame. The right operand avoids the function's list variables.
:::

:::readable MojoGrimoire.Soundness.ScalarAssign.assignedSource (fingerprint := "11168537221364288647")
A valid assignment of a scalar value none of whose calls runs code of a struct and that avoids the function's list variables writes an owned variable or a `mut` parameter. It fills the innermost matching binding while preserving its name, type and access mode. The root write is appended to the change history, after the changes its value records. All other validation facts are preserved.
:::

:::readable MojoGrimoire.Soundness.checkedScalarAssign (fingerprint := "9160301308593633041")
Such a valid assignment, in either phase of validation, whether or not it is reachable, identifies the destination as its effect and preserves the phase, the mode of validation and reachability. Where ownership is validated, in a frame that agrees with the store, it writes a value of the declared type, or stops early, for lack of fuel or stack or at an index out of bounds.
:::
