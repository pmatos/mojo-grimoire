import VersoManual
import MojoGrimoire.Parse.LibraryTypes
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Declaring the types of hashers" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.anyWriter MojoGrimoire.Parse.hasNoTypes MojoGrimoire.Parse.libraryDecl MojoGrimoire.Parse.unfitDecl MojoGrimoire.Parse.libraryParts
*Definition: the library types of a program.* A program declares each type
of dictionaries that it uses, after the type of its pairs, each type of sets, and the
type that hashes a $`T` for each $`T` that it hashes, after the type of the hashers. A table that names its own hasher
comes after the type that hashes its keys so. A type that holds views or pointers names their origins,
and is declared once for all of these. A type of shared
owners comes after that of what they share. `Allocation[T]`, `ThinAllocation[T]`
and `ManagedAllocation[T]`, whose methods name each other, come after `Layout[T]`.
It declares each type `Atomic[T]` that it uses too, and `NoneType`. A type of vectors is
declared once, and so is one of static tuples or of another collection, and the type of a parameter that takes
any writer, of which the program knows only that it conforms to `Writer`. A
counter is declared after the type of a key with its count. The errors that a dictionary or an
optional value raises have types that are declared before it. An iterator is
declared after the iterators that it holds. Neither a type of iterators nor one of static tuples
has a declaration when its arguments do not fit (`unfitDecl`).
:::

:::readable MojoGrimoire.Parse.neverDecl
*Definition: the type `Never`.* It is a struct that nothing can make a value
of. It converts to no other type, and can be neither printed nor tested. It can
be the argument of a type parameter, `List[Never]`.
:::

:::readable MojoGrimoire.Parse.hashDecl MojoGrimoire.Parse.ownHashDecl
*Definition: the types that hash.* The type that hashes a $`T` has the rule of the section on
hashers for $`T`, with the hasher of the library or with one of the program. Where a $`T` holds views or
pointers, it takes their origins from the value, which do not count for the hash.
:::

```pins
MojoGrimoire.Parse.anyWriter 7316894492206864405

MojoGrimoire.Parse.libraryDecl 14876064155233004249

MojoGrimoire.Parse.libraryParts 14440824897427976877

MojoGrimoire.Parse.neverDecl 16350367474871061925

MojoGrimoire.Parse.hasNoTypes 768854710619189418

MojoGrimoire.Parse.unfitDecl 9032259815189962894

MojoGrimoire.Parse.hashDecl 2652568127702038693

MojoGrimoire.Parse.ownHashDecl 15542468690361379156
```
