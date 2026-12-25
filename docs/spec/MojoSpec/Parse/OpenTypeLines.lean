import VersoManual
import MojoGrimoire.Parse.OpenTypeLines
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Types that need compile-time code: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.bracketsCall MojoGrimoire.Parse.computesLength MojoGrimoire.Parse.openVectorLine MojoGrimoire.Parse.anyTuple MojoGrimoire.Parse.openTypeLine
*Definition: types of compile-time code.* A vector type whose number of lanes is
no literal, `SIMD[DType.int8, n]`, makes the code that holds it compile-time code, and
so does an array whose length is computed, `Array[Int, 1 + 2]` or `Array[Int, f(1)]`.
So does a type with `_` in its brackets, and a type of the library that has
parameters where they are not written, `x: SIMD`, `x: Tuple`, `List[Array]`, or written by
name, `Dict[V=Int, ...]`. So does a type that is a parameter of another value,
`x.T`.
:::

```pins
MojoGrimoire.Parse.openVectorLine 13593982647680099915

MojoGrimoire.Parse.openTypeLine 17404623552860327853

MojoGrimoire.Parse.bracketsCall 5725965105147407539

MojoGrimoire.Parse.anyTuple 13209583777315019507

MojoGrimoire.Parse.computesLength 8305837875615703061
```
