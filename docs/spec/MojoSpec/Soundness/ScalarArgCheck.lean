import VersoManual
import MojoGrimoire.Soundness.ScalarArgCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Validating the arguments of a call" =>

:::moduleDocs (fingerprint := "9956463511785872205")
:::

In a program of the fragment of struct parameters, the arguments of a call are validated one by one, by their form, against parameters that may take them: an `Int` or `Bool` parameter passed `read` or `var` takes its argument by value, a `mut` one takes a variable by reference, and a struct parameter takes a construction by reference. Validating an argument reads the state, changing nothing but the changes it records, and a valid argument has its parameter's type. A place passed as an argument is read once every argument is evaluated, so it is validated again at that point, which only reads the state.

:::readable MojoGrimoire.Soundness.ScalarCheck.expectSame MojoGrimoire.Soundness.ScalarCheck.markReads (fingerprint := "14924871441029951806")
Comparing the type of an argument with its parameter's reads the state, and succeeds only when the two types are the same. Taking the position of a read in the history of changes reads the state.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.scalarCheckVariableRead MojoGrimoire.Soundness.ScalarCheck.scalarCheckVariableCopy MojoGrimoire.Soundness.ScalarCheck.variableUse (fingerprint := "2380383620311104560")
Using a variable by reference reads its place, and using it by value copies its place. In a frame of the fragment, either use of a variable that is neither a list variable nor a struct parameter reads the state and has the variable's type; where ownership is validated, the variable is initialized.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.lateLocs_call (fingerprint := "4772419984311588936")
In a program of the fragment, a call of a function that runs no code of a struct, or a construction, whatever its arguments, points into no place, so an operand evaluated after it has nothing of it to change before the operation reads it.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.scalarPlaces MojoGrimoire.Soundness.ScalarCheck.scalarLateLocs MojoGrimoire.Soundness.ScalarCheck.scalarLiteralLocs (fingerprint := "9979109530426437783")
In a program of the fragment, the only place an argument is read from late is the argument itself when it is a place: a variable or a field read. An argument has no list or array literal element to read late.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.recheckPlacesReads MojoGrimoire.Soundness.ScalarCheck.recheckLocsReads (fingerprint := "14287349092814874060")
Validating again, at any position in the history of changes, the places that operands are read from late reads the state.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.printLocs MojoGrimoire.Soundness.ScalarCheck.printRecheck MojoGrimoire.Soundness.ScalarCheck.printLiterals (fingerprint := "11831094593033950840")
In a program of the fragment, the only places that the arguments of `print`
are read from late are their variables and fields, with their marks;
checking them again, at any marks, reads the state. No argument of `print`
holds literal storage that a delayed check would visit.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.resultCopyRetry (fingerprint := "14392104776414683224")
When an operand is validated as a value of the type `t`, and its first validation reads the state and gives a type with some property, the whole validation, which may retry after an implicit copy, reads the state, and `t` has that property. The retry never succeeds.
:::
