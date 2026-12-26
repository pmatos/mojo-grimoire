import VersoManual
import MojoGrimoire.Core.TypeText
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The names of types in representations" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.namedInModule MojoGrimoire.Core.typeText MojoGrimoire.Core.preludeTypePaths MojoGrimoire.Core.placeTypeText
*Rule: the name of a type in a representation.* An `Int` is
`SIMD[DType.int, 1]`, and every other number likewise. `Bool` and `String` are
themselves. A list is `List[T]`, with the name of the type of its elements,
and an array is `Array[T, 2]`. A view of a text is `StringSpan[{}, {}]`.
A view of elements is `Span[mut=True, T]` when it may change them, and `Span[mut=False, T]`
when it only reads.

Inside the name of another type, an array gives the type of its length too:
`List[Array[Bool, 3 : SIMD[DType.int, 1]]]`. Two types deep or more, the name
of a generic type other than `List` starts with its module:
`List[List[std.collections.optional.Optional[SIMD[DType.int, 1]]]]`. So do the names of
`NoneType`, `Error` and `DType`. There a pointer and a view say first whether
they may change what they show,
`std.memory.pointer.Pointer[True, {}, Bool, {}, {0}]`, and the type of a function is
`std.builtin._stubs.__MLIRType[<unprintable>]`.
:::

```pins
MojoGrimoire.Core.namedInModule 16652918576840486592

MojoGrimoire.Core.typeText 14148765305250175527

MojoGrimoire.Core.preludeTypePaths 595509251582040182

MojoGrimoire.Core.placeTypeText 14693303578661027608
```
