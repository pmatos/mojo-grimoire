import VersoManual
import MojoGrimoire.Parse.OpenTypeLines
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Types that need compile-time code: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.bracketsCall MojoGrimoire.Parse.openVectorLine MojoGrimoire.Parse.openTypeLine
*Definition: types of compile-time code.* A vector type whose number of lanes is
no literal, `SIMD[DType.int8, n]`, makes the code that holds it compile-time code, and
so does an array whose length a call gives, `Array[Int, f(1)]`.
So does a type with `_` in its brackets, and a type of the library that has
parameters where they are not written, `x: SIMD`, `List[Array]`, or written by
name, `Dict[V=Int, ...]`. So does a type that is a parameter of another value,
`x.T`.
:::

:::readable MojoGrimoire.Parse.appliesToExpression MojoGrimoire.Parse.writesTypeExpression
*Definition: types that an expression gives.* An expression in the place of a type,
as in `x: Int if big else Bool` or `Optional[Int if big else Bool]()`, is compile-time
code too, and so is the length of an array that is no literal.
:::

:::readable MojoGrimoire.Parse.comptimeLine
*Definition: programs with compile-time code.* A program has compile-time code when
it has the word `comptime`, calls `materialize`, `conforms_to` or `rebind`, declares a
constant, takes a parameter in brackets other than a type bounded by traits, or
names a vector type whose parameters are not written out, or a type that leaves a
parameter open, gives a generic
function a type with arguments of its own, `f[Optional[Int]]`, other than a list
or an array (`appliedArgumentLine`), asks for the name of a function with `reflect_fn`, or
has a default value that must be computed (`computedDefault`). So does one that may give a
type parameter a pointer or a view (`passesOrigins`).
The word `comptime` as the name of a method, `s.comptime()`, is no such code.
:::

```pins
MojoGrimoire.Parse.openVectorLine 15814242512539866057

MojoGrimoire.Parse.openTypeLine 556108922555612324

MojoGrimoire.Parse.appliesToExpression 4432821150678484095

MojoGrimoire.Parse.writesTypeExpression 10833105882093816696

MojoGrimoire.Parse.bracketsCall 5725965105147407539

MojoGrimoire.Parse.comptimeLine 17131621287241058227
```
