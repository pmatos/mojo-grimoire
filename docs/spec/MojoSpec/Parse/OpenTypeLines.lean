import VersoManual
import MojoGrimoire.Parse.OpenTypeLines
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Types that need compile-time code: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.bracketsCall MojoGrimoire.Parse.computesLength MojoGrimoire.Parse.namesLength MojoGrimoire.Parse.computedIndexLine MojoGrimoire.Parse.openVectorLine MojoGrimoire.Parse.anyTuple MojoGrimoire.Parse.openTypeLine
*Definition: types of compile-time code.* A vector type whose number of lanes is
no literal, `SIMD[DType.int8, n]`, makes the code that holds it compile-time code, and
so does an array whose length is computed, `Array[Int, 1 + 2]` or `Array[Int, f(1)]`, or
a name, `Array[Int, n]`. The size of a set of bits that is no whole number, `BitSet[2.5]`,
and a subscript of a tuple that is computed, `t[1 + 1]`, do the same.
So does a struct with origin parameters by its name alone as the argument of a generic function, `f[V]()`, a type with `_` in its brackets, and a type of the library that has
parameters where they are not written, `x: SIMD`, `x: Tuple`, `x: Variant`, `List[Array]`, or written by
name, `Dict[V=Int, ...]`. A struct or a function of the program with parameters by name,
`f[n=1]()`, does too. So does a type that is a parameter of another value,
`x.T`, and the type of literals of a variable with a value, `var x: IntLiteral = 3`.
:::

:::readable MojoGrimoire.Parse.appliesToExpression MojoGrimoire.Parse.writesTypeExpression
*Definition: types that an expression gives.* An expression in the place of a type,
as in `x: Int if big else Bool` or `Optional[Int if big else Bool]()`, is compile-time
code too, and so are the length of an array that is no literal and a function type with parameters in brackets. So is a member or a subscript
of a variable or of a type parameter, such as `y: x.E`.
:::

```pins
MojoGrimoire.Parse.openVectorLine 3002322603381054255

MojoGrimoire.Parse.openTypeLine 11767526059329367148

MojoGrimoire.Parse.appliesToExpression 4432821150678484095

MojoGrimoire.Parse.writesTypeExpression 4840441823940536178

MojoGrimoire.Parse.bracketsCall 5725965105147407539

MojoGrimoire.Parse.anyTuple 13209583777315019507

MojoGrimoire.Parse.computesLength 8305837875615703061

MojoGrimoire.Parse.namesLength 13167857658567942406

MojoGrimoire.Parse.computedIndexLine 10470041683951485909
```
