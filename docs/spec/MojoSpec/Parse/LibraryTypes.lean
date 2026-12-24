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
of dictionaries that it uses, after the type of its pairs, each type of sets, and the
type that hashes a $`T` for each $`T` that it hashes, after the type of the hashers.
A type of vectors is declared once, and so is one of static tuples or of another collection.
A counter is declared after the type of a key with its count.
:::

```pins

MojoGrimoire.Parse.libraryDecl 1898868899910887225

MojoGrimoire.Parse.libraryParts 18192845368714731396
```
