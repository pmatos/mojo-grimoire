import VersoManual
import MojoGrimoire.Parse.OpenTypeLines
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Types that need compile-time code: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.openVectorLine MojoGrimoire.Parse.openTypeLine
*Definition: types of compile-time code.* A vector type whose number of lanes is
no literal, `SIMD[DType.int8, n]`, makes the code that holds it compile-time code.
So does a type with `_` in its brackets, and a type of the library that has
parameters where they are not written, `x: SIMD`, `List[Array]`, or written by
name, `Dict[V=Int, ...]`. So does a type that is a parameter of another value,
`x.T`.
:::

:::readable MojoGrimoire.Parse.appliesToExpression MojoGrimoire.Parse.writesTypeExpression
*Definition: types that an expression gives.* An expression in the place of a type,
as in `x: Int if big else Bool` or `Optional[Int if big else Bool]()`, is compile-time
code too, and so is the length of an array that is no literal. So is a member or a subscript
of a variable or of a type parameter, such as `y: x.E`.
:::

```pins
MojoGrimoire.Parse.openVectorLine 14682276602277821403

MojoGrimoire.Parse.openTypeLine 556108922555612324

MojoGrimoire.Parse.appliesToExpression 4432821150678484095

MojoGrimoire.Parse.writesTypeExpression 3301377570636095393
```
