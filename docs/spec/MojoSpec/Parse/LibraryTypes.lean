import VersoManual
import MojoGrimoire.Parse.LibraryTypes
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Declaring the types of hashers" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.libraryDecl MojoGrimoire.Parse.libraryParts
*Definition: the library types of a program.* A program declares each type
of dictionaries that it uses, after the type of its pairs, and the
type that hashes a $`T` for each $`T` that it hashes, after the type of the hashers. A type of shared
owners comes after that of what they share, and `Allocation[T]` after `Layout[T]`.
A type of vectors is declared once.
:::

```pins
MojoGrimoire.Parse.libraryDecl 5454138298070665586

MojoGrimoire.Parse.libraryParts 17909966523380507254
```
