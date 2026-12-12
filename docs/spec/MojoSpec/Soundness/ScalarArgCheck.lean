import VersoManual
import MojoGrimoire.Soundness.ScalarArgCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Validating the arguments of a call" =>

:::moduleDocs
:::

In a program of the fragment of struct parameters, the arguments of a call are validated one by one, by their form, against parameters that may take them: an `Int` or `Bool` parameter passed `read` or `var` takes its argument by value, a `mut` one takes a variable by reference, and a struct parameter takes a construction by reference. Validating an argument reads the state, changing nothing but the changes it records, and a valid argument has its parameter's type. A place passed as an argument is read once every argument is evaluated, so it is validated again at that point, which only reads the state.

:::readable MojoGrimoire.Soundness.ScalarCheck.expectSame MojoGrimoire.Soundness.ScalarCheck.markReads
Comparing the type of an argument with its parameter's, when it does not convert to it as a function type does, reads the state, and succeeds only when the two types are the same. Taking the position of a read in the history of changes reads the state.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.scalarCheckVariableRead MojoGrimoire.Soundness.ScalarCheck.scalarCheckVariableCopy MojoGrimoire.Soundness.ScalarCheck.aliasRootInit MojoGrimoire.Soundness.ScalarCheck.variableUse
Using a variable by reference reads its place, and using it by value copies its place. Where ownership is validated, a valid read of a reference whose only origin is a whole variable finds that variable initialized. In a frame of the fragment, either use of a variable that is neither a list variable nor a struct parameter reads the state and has the variable's type; where ownership is validated, the variable is initialized, or, for a reference, the variable it points into is.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.lateLocs_call
In a program of the fragment, a call of a function that runs no code of a struct, or a construction, whatever its arguments, points into no place, so an operand evaluated after it has nothing of it to change before the operation reads it.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.scalarPlaces MojoGrimoire.Soundness.ScalarCheck.scalarLateLocs MojoGrimoire.Soundness.ScalarCheck.scalarLiteralLocs
In a program of the fragment, the only place an argument is read from late is the argument itself when it is a place: a variable, a field read or a list element. An argument has no list or array literal element to read late.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.recheckPlacesReads MojoGrimoire.Soundness.ScalarCheck.recheckLocsReads
Validating again, at any position in the history of changes, the places that operands are read from late reads the state.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.resultCopyRetry
When an operand is validated as a value of the type `t`, and its first validation reads the state and gives a type with some property, which no type that converts to `t` as a function type does has, the whole validation, which may retry after an implicit copy, reads the state, and `t` has that property. The retry never succeeds.
:::

```pins
MojoGrimoire.Soundness.ScalarCheck.expectSame 8427430897355823500

MojoGrimoire.Soundness.ScalarCheck.markReads 7773676458306196618

MojoGrimoire.Soundness.ScalarCheck.scalarCheckVariableRead 16667135246759906898

MojoGrimoire.Soundness.ScalarCheck.scalarCheckVariableCopy 8618767883955894196

MojoGrimoire.Soundness.ScalarCheck.aliasRootInit 15276840083704592692

MojoGrimoire.Soundness.ScalarCheck.variableUse 14463903371978232892

MojoGrimoire.Soundness.ScalarCheck.lateLocs_call 4772419984311588936

MojoGrimoire.Soundness.ScalarCheck.scalarPlaces 11513257165888154724

MojoGrimoire.Soundness.ScalarCheck.scalarLateLocs 11424843426657482952

MojoGrimoire.Soundness.ScalarCheck.scalarLiteralLocs 2875389409979296953

MojoGrimoire.Soundness.ScalarCheck.recheckPlacesReads 14275829223777258163

MojoGrimoire.Soundness.ScalarCheck.recheckLocsReads 12390200798330866760

MojoGrimoire.Soundness.ScalarCheck.resultCopyRetry 727292975545318980
```
