import VersoManual
import MojoGrimoire.Parse.LibraryTypes
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Declaring the types of hashers" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.anyWriter MojoGrimoire.Parse.libraryDecl MojoGrimoire.Parse.libraryParts
*Definition: the library types of a program.* A program declares each type
of dictionaries that it uses, after the type of its pairs, and the
type that hashes a $`T` for each $`T` that it hashes, after the type of the hashers.
A type of vectors is declared once, and so is the type of a parameter that takes
any writer, of which the program knows only that it conforms to `Writer`.
:::

```pins
MojoGrimoire.Parse.anyWriter 7316894492206864405

MojoGrimoire.Parse.libraryDecl 8265766248867509922

MojoGrimoire.Parse.libraryParts 872173670740464863
```
