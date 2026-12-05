import VersoManual
import MojoGrimoire.Soundness.ScalarCallOperand
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Validating a call inside an expression" =>

:::moduleDocs (fingerprint := "16132774888572570083")
:::

In a program of scalar functions, a call with no arguments may appear as a statement, as an operand of an operator, as the value of a declaration, an assignment or a `return`, as a printed value or as a condition. Wherever it appears, validating it reads the state and changes nothing, the same however the value is used, and a valid call has its function's result type. The position may still reject that type: a call that gives back `None` cannot be printed, nor initialize an `Int`.

:::readable MojoGrimoire.Soundness.rejectCalledVar_unbound (fingerprint := "10312282231772938363")
A variable of type `Int` or `Bool` cannot be called. In a frame of such variables, a valid call `f()` therefore names no variable `f`: a local of that name hides the function, and the call is invalid.
:::

:::readable MojoGrimoire.Soundness.checkedCallOperand (fingerprint := "2856198344266947701")
A valid call with no arguments runs a function of the program with no parameters and no origin, and has the function's result type. It passes no argument, so it has nothing to check against a parameter, nothing to read again and nothing to change. A call to a name that no function declares, `len()` and `range()` included, is invalid.
:::

:::readable MojoGrimoire.Soundness.locOfAs_call MojoGrimoire.Soundness.lateLocs_call (fingerprint := "3544233925862839877")
Such a call points into no place. An operand evaluated after it therefore has nothing of it to change before the operation reads it.
:::
