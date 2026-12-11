import VersoManual
import MojoGrimoire.Soundness.ScalarCallCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Validating an expression statement" =>

:::moduleDocs
:::

A statement may evaluate an expression and discard its result. In a program of the fragment of struct parameters, validation gives that expression a type and preserves the state apart from the recorded changes.

:::readable MojoGrimoire.Soundness.tempOrigin_call MojoGrimoire.Soundness.checkSetterReads
A call to a function of a program of the fragment of struct parameters that runs no code of a struct, whatever its arguments, points into no temporary value. Validating a call statement as the setter of a subscript, which an assignment to a subscript is made into, puts back the state it started from.
:::

:::readable MojoGrimoire.Soundness.deadCall_call
A call of a free function in the scalar fragment supplies no result
through a `var` origin. Checking for such an origin preserves the state.
:::

:::readable MojoGrimoire.Soundness.checkedScalarExprStmt
In a scope of variables with ordinary names and the types and conventions of the fragment, validating an expression statement that is no place reads the state. If the expression uses list variables and references only where the fragment allows, a valid statement gives it a type.
:::

:::readable MojoGrimoire.Soundness.locateReadsFields MojoGrimoire.Soundness.checkedPlaceExprStmt MojoGrimoire.Soundness.checkedElemExprStmt MojoGrimoire.Soundness.checkedExprStmt
A place of fields on a line of its own reaches no element, so locating it needs no initialized value and changes nothing. Validating such a place, or a bare variable or reference, types it and locates it, and the variable, the variable a reference points into, or the field of a `read` parameter need not be initialized. Validating an element of a list variable on a line of its own validates its index and types the element, and where ownership is validated the list must be initialized. A valid expression statement of the fragment keeps its frame and the state of every variable in either phase of validation, whether or not its path can be reached.
:::

```pins
MojoGrimoire.Soundness.deadCall_call 17670348551969415218

MojoGrimoire.Soundness.tempOrigin_call 11644516578378806926

MojoGrimoire.Soundness.checkSetterReads 16544720552190675944

MojoGrimoire.Soundness.checkedScalarExprStmt 2689846433580284007

MojoGrimoire.Soundness.locateReadsFields 12138163546565884135

MojoGrimoire.Soundness.checkedPlaceExprStmt 9515466400986360874

MojoGrimoire.Soundness.checkedElemExprStmt 329762674018167088

MojoGrimoire.Soundness.checkedExprStmt 3823190344978455459
```
