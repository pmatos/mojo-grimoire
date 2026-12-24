import VersoManual
import MojoGrimoire.Comptime.Expression
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Expressions of compile-time code: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.madeImplicitly MojoGrimoire.Comptime.use
*Rule: using a constant in the running program.* A use of a constant makes a
fresh value of it where it stands. Only a value of a type that is copied
implicitly is made so. For any other type, such as a list, the use is
`notMaterializable`: the program writes `materialize[N]()`, or asks for what it needs at compile
time, `comptime (len(N))`. In compile-time code a constant is used without being
made. A variable of the running program has no value there. A number
of lanes of the type `SIMDLength` and a `DType` make no values of the running
program here.
:::

:::readable MojoGrimoire.Comptime.construct
*Rule: constructing a value of a type.* A type of the library that is called constructs
a value from the arguments. The type of an array is constructed by its own constructors.
A pointer's type takes an address, given by name.
:::

:::readable MojoGrimoire.Comptime.misfits MojoGrimoire.Comptime.fitsOpened MojoGrimoire.Comptime.callOpen
*Rule: calling a function with parameters.* A call runs the instance that its
parameters name. Of several functions with one name it runs the one that fits it
best (`chosenRival`), if it takes the arguments: with `f(x: P[3, _])`, a `P[4, 5]` does
not fit. An argument of the wrong type is reported before a parameter
that has no value, and before a claim that does not hold.
:::

:::readable MojoGrimoire.Comptime.methodOpen
*Rule: methods with parameters.* A method may have parameters of its own, after
those of its struct: `p.m[3](x)`. Among several methods of one name a call runs the
one that fits it best, the receiver being its first argument.
:::

:::readable MojoGrimoire.Comptime.isVariantType MojoGrimoire.Comptime.heldPlaceOf MojoGrimoire.Comptime.indexOf MojoGrimoire.Comptime.placeStep
*Definition: places.* A place that starts at a constant is a part of the value
made for the use. An element of a tuple needs an index known at compile time:
a literal, a constant or a parameter. The index of a variant is a type. A type that takes no parameters has no
brackets: `arityMismatch`.
:::

```pins
MojoGrimoire.Comptime.madeImplicitly 10188024735085308621

MojoGrimoire.Comptime.use 13510359876151133834

MojoGrimoire.Comptime.construct 2833734507214985095

MojoGrimoire.Comptime.callOpen 14918616645222270939
MojoGrimoire.Comptime.methodOpen 10450007578611758212

MojoGrimoire.Comptime.heldPlaceOf 9519380888181032709

MojoGrimoire.Comptime.indexOf 2110815061670274996

MojoGrimoire.Comptime.placeStep 9780587900635727039

MojoGrimoire.Comptime.fitsOpened 14379298372671211419

MojoGrimoire.Comptime.isVariantType 10844200516059690277

MojoGrimoire.Comptime.misfits 5621092272719452439
```
