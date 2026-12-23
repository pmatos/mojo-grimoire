import VersoManual
import MojoGrimoire.Parse.LibraryTypes
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Declaring the types of hashers" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.libraryDecl MojoGrimoire.Parse.libraryParts
*Definition: the types of hashers of a program.* A program declares the
type that hashes a $`T` for each $`T` that it hashes, after the type of the hashers.
:::

:::readable MojoGrimoire.Parse.neverDecl
*Definition: the type `Never`.* It is a struct that nothing can make a value
of. It converts to no other type, and can be neither printed nor tested.
:::

```pins

MojoGrimoire.Parse.libraryDecl 12851614431097278562

MojoGrimoire.Parse.libraryParts 7998367654508958873

MojoGrimoire.Parse.neverDecl 1127061108502249636
```
