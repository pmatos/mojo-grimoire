import VersoManual
import MojoGrimoire.Soundness.ScalarArgCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Validating the arguments of a call" =>

:::moduleDocs (fingerprint := "5677861471574986455")
:::

In a program of the fragment of list locals, an argument for an `Int` or `Bool` parameter passed `read` or `var` is passed by value; one passed `mut` is a variable, passed by reference. Validating an argument reads the state, changing nothing but the changes it records, and a valid argument has its parameter's type. A variable passed as an argument is read once every argument is evaluated, so it is validated again at that point; a change recorded since then invalidates no whole variable.

:::readable MojoGrimoire.Soundness.ScalarCheck.expectSame MojoGrimoire.Soundness.ScalarCheck.markReads (fingerprint := "14924871441029951806")
Comparing the type of an argument with its parameter's reads the state, and succeeds only when the two types are the same. Taking the position of a read in the history of changes reads the state.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.scalarCheckVariableRead MojoGrimoire.Soundness.ScalarCheck.scalarCheckVariableCopy MojoGrimoire.Soundness.ScalarCheck.variableUse (fingerprint := "15112449534162567674")
Using a variable by reference reads its place, and using it by value copies its place. In a frame of variables, each owned, `read` or `mut`, each an `Int` or a `Bool`, or a list of either when the function's list variables name it, either use of a variable that is no list variable reads the state and has the variable's type; where ownership is validated, the variable is initialized.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.locOfAs_call MojoGrimoire.Soundness.ScalarCheck.lateLocs_call (fingerprint := "5159977728401834133")
In a program of the fragment of list locals, a call that runs no code of a struct, whatever its arguments, points into no place. An operand evaluated after it therefore has nothing of it to change before the operation reads it.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.scalarPlaces MojoGrimoire.Soundness.ScalarCheck.scalarLateLocs MojoGrimoire.Soundness.ScalarCheck.scalarLiteralLocs (fingerprint := "4029226074028312510")
In a program of the fragment of list locals, the only place a scalar expression none of whose calls runs code of a struct is read from late is the expression itself when it is a variable. A scalar expression has no list or array literal element to read late.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.recheckOne (fingerprint := "3809671049571951600")
In a frame of variables that are no references bound with `ref`, when validating a scalar expression by reference reads the state, validating again, at any position in the history of changes, the place it is read from late reads the state too.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.resultCopyRetry (fingerprint := "14392104776414683224")
When an operand is validated as a value of the type `t`, and its first validation reads the state and gives a type with some property, the whole validation, which may retry after an implicit copy, reads the state, and `t` has that property. The retry never succeeds.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.notPlaceMut MojoGrimoire.Soundness.ScalarCheck.scalarArgument MojoGrimoire.Soundness.ScalarCheck.scalarArguments (fingerprint := "14753190942591390556")
Take scalar arguments none of whose calls runs code of a struct. A scalar argument that is no place is invalid for a `mut` parameter. When validating a scalar argument for a scalar parameter reads the state, by reference or by value, validating it as the argument of that parameter reads the state, gives it the parameter's type, gives the places it is read from late, and, for a `mut` parameter, makes it a variable. Validating the scalar arguments of a call against scalar parameters reads the state, finds exactly one argument for each parameter, gives each its parameter's type, gives, for each, the places it is read from late, and makes the argument of each `mut` parameter a variable.
:::
