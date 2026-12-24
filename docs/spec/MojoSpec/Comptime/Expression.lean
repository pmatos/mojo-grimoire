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

:::readable MojoGrimoire.Comptime.construct MojoGrimoire.Comptime.initParams MojoGrimoire.Comptime.structScope MojoGrimoire.Comptime.constructOpen
*Rule: constructing a struct with parameters.* `Box[Int](1)` constructs a
value of the instance `Box[Int]`. In `Box(1)` the parameters come from the
arguments, by the first initializer that they fit. When none fits, it is
`noMatchingInit`. The type of an array is constructed by its own constructors.
A pointer's type takes an address, given by name.
:::

:::readable MojoGrimoire.Comptime.misfits MojoGrimoire.Comptime.fitsOpened MojoGrimoire.Comptime.callOpen
*Rule: calling a function with parameters.* A call runs the instance that its
parameters name. Of several functions with one name it runs the first whose
parameters and claims fit, and it is `ambiguousCall` when two with the same
parameters do. The fewer parameters the types of its arguments leave open, the
earlier a function is tried, and two that both leave the same number open are
ambiguous where both fit. One that takes each argument as it is goes before one
that wraps an argument in an `Optional`. A literal of a list fits a `List`, an
`Array`, a `Deque` and a `LinkedList`, and one of a dictionary only a `Dict`. When none of several fits, the call is
`noMatchingInit`. An argument of the wrong type is reported before a parameter
that has no value, and before a claim that does not hold.
:::

:::readable MojoGrimoire.Comptime.methodOpen
*Rule: methods with parameters.* A method may have parameters of its own, after
those of its struct: `p.m[3](x)`.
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

MojoGrimoire.Comptime.initParams 10998478855249267369

MojoGrimoire.Comptime.constructOpen 9815916582511733801

MojoGrimoire.Comptime.callOpen 15824195780163202205

MojoGrimoire.Comptime.methodOpen 15545135493810110931

MojoGrimoire.Comptime.heldPlaceOf 9519380888181032709

MojoGrimoire.Comptime.indexOf 2110815061670274996

MojoGrimoire.Comptime.placeStep 9780587900635727039

MojoGrimoire.Comptime.structScope 4262812064832458511

MojoGrimoire.Comptime.fitsOpened 7170323967792081891

MojoGrimoire.Comptime.isVariantType 10844200516059690277

MojoGrimoire.Comptime.misfits 5621092272719452439
```
