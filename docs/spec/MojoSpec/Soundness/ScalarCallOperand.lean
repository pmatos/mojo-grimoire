import VersoManual
import MojoGrimoire.Soundness.ScalarCallOperand
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Validating a call inside an expression" =>

:::moduleDocs (fingerprint := "16308176398678000231")
:::

In a program of scalar functions, a call with scalar arguments may appear as a statement, as an operand of an operator, as an argument of another call, as the value of a declaration, an assignment or a `return`, as a printed value or as a condition. Wherever it appears, validating it reads the state and changes nothing, the same however the value is used. Its arguments are passed by value, so none is a location that another could alias or that the call could change. A valid call gives each argument its parameter's type, and has its function's result type. The position may still reject that type: a call that gives back `None` cannot be printed, nor initialize an `Int`.

:::readable MojoGrimoire.Soundness.rejectCalledVar_unbound (fingerprint := "10312282231772938363")
A variable of type `Int` or `Bool` cannot be called. In a frame of such variables, a valid call `f(...)` therefore names no variable `f`: a local of that name hides the function, and the call is invalid.
:::

:::readable MojoGrimoire.Soundness.setBack MojoGrimoire.Soundness.typeFirstReads MojoGrimoire.Soundness.lookupReads MojoGrimoire.Soundness.requireInPlaceReads MojoGrimoire.Soundness.exclusiveNil (fingerprint := "1498955679011591918")
A step that puts back the state it started from reads the state. So does typing the arguments of a call before its first, looking up a variable, requiring that the receiver of a method that changes it in place may change, and checking an empty list of locations for aliasing.
:::

:::readable MojoGrimoire.Soundness.scalarRecheckLocs MojoGrimoire.Soundness.scalarRecheckLiterals MojoGrimoire.Soundness.scalarChangedArgs (fingerprint := "7701808296982635510")
In a frame of `Int` and `Bool` variables, each owned or read-only, validating again, once every argument is evaluated, the variables that scalar arguments are read from reads the state, since no change was recorded after they were validated. Validating again the literals among scalar arguments reads the state, since there are none. A call to a function with scalar parameters changes the place of no argument, since none is passed `mut`.
:::

:::readable MojoGrimoire.Soundness.checkedCallOperand (fingerprint := "12043521567233365495")
In a program of scalar functions and a frame of `Int` and `Bool` variables, each owned or read-only, when validating each argument of a scalar call reads the state, validating the call reads the state, however its value is used. A valid call runs a function of the program that no variable hides, passes one argument of its parameter's type for each parameter, and has the function's result type.
:::
