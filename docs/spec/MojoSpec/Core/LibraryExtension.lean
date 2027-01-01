import VersoManual
import MojoGrimoire.Core.LibraryExtension
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Extensions of the types of the library" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.libraryParams MojoGrimoire.Core.onlyInferred MojoGrimoire.Core.libraryParamNames MojoGrimoire.Core.isLiteralTarget MojoGrimoire.Core.libraryName? MojoGrimoire.Core.Program.extendedLibrary
*Definition: the types of the library that can be extended.* An extension may name a
struct of the library, such as `List`, `Dict`, `Optional`, `Tuple`, `String` or `Mutex`. `Int`,
`UInt8` and `Float64` are no structs but other names of `SIMD`, so they cannot be
extended, while an extension of `SIMD` adds its members to all of them. In the
extension, `Self.T` is the parameter `T` of the type, with the names that the
table gives. The parameter `origin` of `BlockingScopedLock` is only inferred, and its type is written
`BlockingScopedLock[origin=o]`. A member cannot have the name of such a parameter: it is `duplicate`. The type of a literal can be extended too, and a literal has these
members beside those of the type that it becomes.
:::

:::readable MojoGrimoire.Core.libraryMemberName MojoGrimoire.Core.libraryConstantName MojoGrimoire.Core.extendedBy? MojoGrimoire.Core.libraryMember? MojoGrimoire.Core.freeInitName MojoGrimoire.Core.madeMethods MojoGrimoire.Core.besideMadeName
*Definition: names of added members.* Each member that extensions add to a type of
the library has a name of its own here, which no program can write. So have an
initializer that is a static method and a method called `copy`, `write_to` or `write_repr_to`: a struct with the
trait `Copyable` or `Writable` has one of these from the language, which goes on being
used where the program does not call the method by its name.
:::

:::readable MojoGrimoire.Core.extendedMake
*Convention.* A value that an initializer of an extension may make, such as `Set[Int](3, True)`, is kept in two forms: as the
type itself makes it, and as the type and the arguments are written.
:::

```pins

MojoGrimoire.Core.libraryParams 6384095697633266498

MojoGrimoire.Core.isLiteralTarget 3117605274643549517

MojoGrimoire.Core.libraryName? 747735534434261957

MojoGrimoire.Core.Program.extendedLibrary 17703092542673371111

MojoGrimoire.Core.libraryMemberName 14279885273322491681

MojoGrimoire.Core.libraryMember? 10778753530757211255

MojoGrimoire.Core.freeInitName 10629906426489973804

MojoGrimoire.Core.madeMethods 2451354206973692022

MojoGrimoire.Core.besideMadeName 5615442854529077978

MojoGrimoire.Core.libraryParamNames 3133566921773443002

MojoGrimoire.Core.libraryConstantName 7648866264714433801

MojoGrimoire.Core.extendedBy? 888143152550454089

MojoGrimoire.Core.extendedMake 3079347908868694000

MojoGrimoire.Core.onlyInferred 14328174302619010247

```
