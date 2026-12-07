import VersoManual
import MojoGrimoire.Soundness.ScalarCallOperand
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Validating a call inside an expression" =>

:::moduleDocs (fingerprint := "17623928052991139998")
:::

In a program of the fragment of list locals, a call with scalar arguments, of a function of the program or of the standard library's `len`, may appear as a statement, as an operand of an operator, as an argument of another call, as the value of a declaration, an assignment or a `return`, as a printed value or as a condition. Wherever it appears, validating it reads the state and records only the changes of the variables it passes `mut`, the same however the value is used. Those variables are the only locations it passes, and a valid call passes each of them once. A valid call of a function gives each argument its parameter's type, and has its function's result type; a valid call of the standard library's `len` has an `Int` or a list variable as its argument, and the type `Int`. The position may still reject that type: a call that gives back `None` cannot be printed, nor initialize an `Int`.

:::readable MojoGrimoire.Soundness.rejectCalledVar_unbound (fingerprint := "390417926283219854")
A variable of type `Int` or `Bool`, or a list, cannot be called. In a frame of such variables, a valid call `f(...)` therefore names no variable `f`: a local of that name hides the function, and the call is invalid.
:::

:::readable MojoGrimoire.Soundness.setBack MojoGrimoire.Soundness.typeFirstReads MojoGrimoire.Soundness.lookupReads MojoGrimoire.Soundness.requireInPlaceReads (fingerprint := "14099891680615444308")
A step that puts back the state it started from reads the state. So does typing the arguments of a call before its first, looking up a variable, and requiring that the receiver of a method that changes it in place may change.
:::

:::readable MojoGrimoire.Soundness.scalarRecheckLocs MojoGrimoire.Soundness.scalarRecheckLiterals (fingerprint := "15078328869691489679")
In a frame of variables, each owned, `read` or `mut`, each an `Int` or a `Bool`, or a list of either when the function's list variables name it, validating again, once every argument is evaluated, the variables that scalar arguments that avoid the list variables are read from reads the state, since no change recorded after they were validated invalidates a whole variable. Validating again the literals among scalar arguments reads the state, since there are none.
:::

:::readable MojoGrimoire.Soundness.lenOperand (fingerprint := "16779813327826178493")
In a program of the fragment of list locals that declares neither a struct nor a function named `len`, and where no variable of that name is visible, validating `len` of a scalar argument none of whose calls runs code of a struct, whose own validation reads the state, reads the state, and succeeds only when the argument is an `Int`: `len` of a `Bool` or of `None` is invalid. A place argument is read where it is; any other is validated once it is located.
:::

:::readable MojoGrimoire.Soundness.lenAnyOperand (fingerprint := "426313670891045462")
In a program of the fragment that declares neither a struct nor a function named `len`, and where no variable of that name is visible, a valid call of `len` of one argument, a scalar argument none of whose calls runs code of a struct and whose own validation reads the state, or a list variable, reads the state, and is the standard library's `len` of an `Int` or of a list variable.
:::

:::readable MojoGrimoire.Soundness.checkedCallOperand (fingerprint := "16217447227636389611")
In a program of the fragment of list locals and a frame of variables, each owned, `read` or `mut`, each an `Int` or a `Bool`, or a list of either when the function's list variables name it, when a scalar call none of whose calls runs code of a struct avoids the list variables and validating each argument that avoids them reads the state, validating the call reads the state, however its value is used. A valid call runs a function of the program that no variable hides, passes one argument of its parameter's type for each parameter, a variable for each `mut` parameter and no variable to two of them, and has the function's result type. A valid call of `len` with one argument, when the program declares no function of that name, is the standard library's `len` of an `Int` or of a list variable, of the type `Int`.
:::
