import VersoManual
import MojoGrimoire.Parse.LibraryValues
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Functions of the prelude as values: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.valueSources MojoGrimoire.Parse.libraryValue MojoGrimoire.Parse.isLibraryValue
*Rule: which names are values.* `chr`, `ascii`, `atol`, `atof` and `input` are functions declared once with no
parameters in brackets, so `var f = chr` gives a function of the type `def(Int) thin -> String`. `abs` is a
value only with a type in brackets, `abs[Int]`. The name of a function that is declared several times,
such as `len`, needs an expected type.
:::

:::readable MojoGrimoire.Parse.withLibraryNames MojoGrimoire.Parse.withLibraryValues
A variable or a function of the program with such a name hides that of the prelude.
:::

```pins
MojoGrimoire.Parse.valueSources 13420617846459457322

MojoGrimoire.Parse.libraryValue 10385553129634679287

MojoGrimoire.Parse.isLibraryValue 8597597415466840493

MojoGrimoire.Parse.withLibraryNames 12389628928111114166

MojoGrimoire.Parse.withLibraryValues 789830315677817275
```
