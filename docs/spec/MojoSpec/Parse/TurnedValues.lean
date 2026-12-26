import VersoManual
import MojoGrimoire.Parse.TurnedValues
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Function values called with names out of order: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.calledInTurn MojoGrimoire.Parse.turnedName MojoGrimoire.Parse.turnedStruct MojoGrimoire.Parse.turnedValueCall
*Rule: arguments given to a value by name.* The type of a function value keeps the names of its parameters, so
`g(b=e1, a=e2)` is a call for a variable `g` of the type `def(a: Int, b: Int) thin -> Int`. It runs `e1` first,
then `e2`, and calls the function with both.
:::

```pins
MojoGrimoire.Parse.calledInTurn 3014799191466370095

MojoGrimoire.Parse.turnedName 5326195891959009392

MojoGrimoire.Parse.turnedStruct 17896686041541246369

MojoGrimoire.Parse.turnedValueCall 10828471038372370445
```
