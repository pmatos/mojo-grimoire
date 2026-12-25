import VersoManual
import MojoGrimoire.Core.TypeText
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The names of types in representations" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.namedInModule MojoGrimoire.Core.typeText
*Rule: the name of a type in a representation.* An `Int` is
`SIMD[DType.int, 1]`, and every other number likewise. `Bool` and `String` are
themselves. A list is `List[T]`, with the name of the type of its elements,
and an array is `Array[T, 2]`. A view of a text is `StringSpan[{}, {}]`.
A view of elements is `Span[mut=True, T]` when it may change them, and `Span[mut=False, T]`
when it only reads.

Inside the name of another type, an array gives the type of its length too:
`List[Array[Bool, 3 : SIMD[DType.int, 1]]]`. Two types deep or more, the name
of a generic type other than `List` starts with its module:
`List[List[std.collections.optional.Optional[SIMD[DType.int, 1]]]]`.
:::

```pins

MojoGrimoire.Core.namedInModule 16652918576840486592

MojoGrimoire.Core.typeText 5277047570630924151
```
