import VersoManual
import MojoGrimoire.Parse.LibraryExtensions
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Members of the types of the library" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.FoundExtension.libraryTarget? MojoGrimoire.Parse.typeParamName MojoGrimoire.Parse.boundTokens MojoGrimoire.Parse.libraryHead
*Definition: the parameters of a type of the library.* A method that an extension adds to
`List` is a function with the parameter `T` of the list before its own parameters in brackets. The type of
the value always tells what it is. A static method of a type with an origin, and a method that gives `self` a type
of its own, as in `self: LockGuard[Int, _]`, have only the parameters of the type that they name.
:::

:::readable MojoGrimoire.Parse.asksOfKeys MojoGrimoire.Parse.forLibrary MojoGrimoire.Parse.receiverParam MojoGrimoire.Parse.libraryMember MojoGrimoire.Parse.libraryItems
*Rule: what `Self` means.* In an extension of `List`, `Self` is `List[T]`, and `Self.T` is `T`. The
parameter `self` has the type `Self`, and `deinit self` takes the value over. `Dict`, `Set` and `Counter` ask
more of their keys than an extension can prove, so `Self(…)` is `unprovenConstraint` there, also when the method repeats the
condition, while `Dict[Self.K, Self.V]()` is not. Everything else is as in an
extension of a struct of the program.
:::

```pins

MojoGrimoire.Parse.FoundExtension.libraryTarget? 12351670676613413865

MojoGrimoire.Parse.typeParamName 3147101962253425101

MojoGrimoire.Parse.boundTokens 1126769195834944285

MojoGrimoire.Parse.libraryHead 6988583842300006981

MojoGrimoire.Parse.forLibrary 2031405278678381294

MojoGrimoire.Parse.receiverParam 17649109445015103487

MojoGrimoire.Parse.libraryMember 15480238857640809044

MojoGrimoire.Parse.libraryItems 5768157205199908052

MojoGrimoire.Parse.asksOfKeys 8062223871991325533

```
