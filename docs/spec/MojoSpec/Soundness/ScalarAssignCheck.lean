import VersoManual
import MojoGrimoire.Soundness.ScalarAssignCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checking a whole scalar assignment" =>

:::moduleDocs
:::

At an assignment, writing a scalar variable replaces its whole value and makes the destination definitely initialized. The assignment is valid in either phase of validation, whether or not it is reachable.

:::readable MojoGrimoire.Soundness.ScalarAssign.wholeFilter MojoGrimoire.Soundness.ScalarAssign.wholeInit MojoGrimoire.Soundness.ScalarAssign.wholeHeld
A root write covers every path of the old variable. The new value is definitely initialized and the cell is no longer known to be empty.
:::

:::readable MojoGrimoire.Soundness.ScalarAssign.declarationPrefix MojoGrimoire.Soundness.ScalarAssign.scalarConstructed MojoGrimoire.Soundness.ScalarAssign.partEndReads
The check for a declaration target can reject an unbound destination. In a program of the fragment of struct parameters, a right operand that is an expression of the fragment introduces no in-place construction, and a successful check for ending the old value preserves the frame.
:::

:::readable MojoGrimoire.Soundness.ScalarAssign.assignedSource
A valid assignment, to a variable that no reference name names, of an expression of the fragment that uses list variables and references only where the fragment allows writes an owned variable or a `mut` parameter. It fills the innermost matching binding while preserving its name, type and access mode. The root write is appended to the change history, after the changes its value records. All other validation facts are preserved.
:::

:::readable MojoGrimoire.Soundness.checkedScalarAssign
Such a valid assignment, in either phase of validation, whether or not it is reachable, identifies the destination as its effect and preserves the phase, the mode of validation and reachability. Where ownership is validated, in a frame that agrees with the store, it writes a value of the declared type, or stops early, for lack of fuel or stack or at an index out of bounds.
:::

:::readable MojoGrimoire.Soundness.ScalarAssign.assignmentValueReads MojoGrimoire.Soundness.ScalarAssign.assignedRootSource
In an assignment, in either phase of validation and whether or not it is reachable, the right operand must have the type of the place assigned, so what the validation of the operand establishes holds of that type, given that no type it establishes it of converts to another as a function type does. A valid assignment to a whole local that no reference name names writes an owned variable or a `mut` parameter when its value is validated as a value, is neither a list literal of an unknown element type nor a bracket literal of type `Int` whose length is not one, and builds nothing in place of the local. The write updates the same binding to record that it is initialized, keeps its name and layout, and keeps the remaining bindings.
:::

```pins
MojoGrimoire.Soundness.ScalarAssign.wholeFilter 8335479824432866137

MojoGrimoire.Soundness.ScalarAssign.wholeInit 16609854256940028701

MojoGrimoire.Soundness.ScalarAssign.wholeHeld 5608799241964705781

MojoGrimoire.Soundness.ScalarAssign.declarationPrefix 4709427597738926785

MojoGrimoire.Soundness.ScalarAssign.scalarConstructed 2925619671411469128

MojoGrimoire.Soundness.ScalarAssign.partEndReads 14388803718575027094

MojoGrimoire.Soundness.ScalarAssign.assignedSource 308676084985364391

MojoGrimoire.Soundness.checkedScalarAssign 16236721549637731222

MojoGrimoire.Soundness.ScalarAssign.assignmentValueReads 7785052574865168888

MojoGrimoire.Soundness.ScalarAssign.assignedRootSource 5245554248735498460
```
