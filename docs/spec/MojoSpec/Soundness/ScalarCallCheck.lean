import VersoManual
import MojoGrimoire.Soundness.ScalarCallCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Validating an expression statement" =>

:::moduleDocs (fingerprint := "6221309131508640919")
:::

A statement may evaluate an expression and discard its result. In a program of the fragment of struct parameters, validation gives that expression a type and preserves the state apart from the recorded changes.

:::readable MojoGrimoire.Soundness.tempOrigin_call MojoGrimoire.Soundness.checkSetterReads (fingerprint := "16528695468158971221")
A call to a function of a program of the fragment of struct parameters that runs no code of a struct, whatever its arguments, points into no temporary value. Validating a call statement as the setter of a subscript, which an assignment to a subscript is made into, puts back the state it started from.
:::

:::readable MojoGrimoire.Soundness.checkedScalarExprStmt (fingerprint := "2689846433580284007")
In a scope of variables with ordinary names and the types and conventions of the fragment, validating an expression statement that is no place reads the state. If the expression uses list variables and references only where the fragment allows, a valid statement gives it a type.
:::

:::readable MojoGrimoire.Soundness.locateReadsFields MojoGrimoire.Soundness.checkedPlaceExprStmt MojoGrimoire.Soundness.checkedElemExprStmt MojoGrimoire.Soundness.checkedExprStmt (fingerprint := "3093476132650061541")
A place of fields on a line of its own reaches no element, so locating it needs no initialized value and changes nothing. Validating such a place, or a bare variable, types it and locates it, and the variable or the field of a `read` parameter need not be initialized. Validating an element of a list variable on a line of its own validates its index and types the element, and where ownership is validated the list must be initialized. A valid expression statement of the fragment keeps its frame and the state of every variable in either phase of validation, whether or not its path can be reached.
:::
