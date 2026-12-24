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
made. A variable of the running program has no value there.
:::

:::readable MojoGrimoire.Comptime.construct MojoGrimoire.Comptime.initParams MojoGrimoire.Comptime.firstOf MojoGrimoire.Comptime.constructOpen
*Rule: constructing a struct with parameters.* `Box[Int](1)` constructs a
value of the instance `Box[Int]`. In `Box(1)` the parameters come from the
arguments, by the first initializer that they fit. When none fits, it is
`noMatchingInit`. The arguments of an array's type are its elements, unless
one is given by name.
:::

:::readable MojoGrimoire.Comptime.candidates MojoGrimoire.Comptime.Name.mentions MojoGrimoire.Comptime.checkGivenOrigins MojoGrimoire.Comptime.callOpen
*Rule: calling a function with parameters.* A call runs the instance that its
parameters name. Of several functions with one name it runs the first whose
parameters and claims fit, and it is `ambiguousCall` when two with the same
parameters do. An argument of the wrong type is reported before a parameter
that has no value, and before a claim that does not hold. A pointer whose origin
is not within the one that the brackets name is `typeMismatch`.
:::

:::readable MojoGrimoire.Comptime.methodOpen
*Rule: methods with parameters.* A method may have parameters of its own, after
those of its struct: `p.m[3](x)`.
:::

:::readable MojoGrimoire.Comptime.heldPlaceOf MojoGrimoire.Comptime.indexOf MojoGrimoire.Comptime.placeStep
*Definition: places.* A place that starts at a constant is a part of the value
made for the use. An element of a tuple needs an index known at compile time:
a literal, a constant or a parameter. A type that takes no parameters has no
brackets: `arityMismatch`.
:::

:::readable MojoGrimoire.Comptime.conforms
*Rule: the traits of a type.* `conforms_to(T, K & L)` holds when the type
`T` has the traits `K` and `L`. For a type parameter this is known only when its
bounds give the trait. Otherwise the answer is a condition that a claim or a
`comptime if` may decide.
:::

```pins
MojoGrimoire.Comptime.madeImplicitly 10188024735085308621

MojoGrimoire.Comptime.use 16463636103739306670

MojoGrimoire.Comptime.construct 10081942396512845095

MojoGrimoire.Comptime.initParams 10998478855249267369

MojoGrimoire.Comptime.firstOf 70696862025112287

MojoGrimoire.Comptime.constructOpen 1140319164384898127

MojoGrimoire.Comptime.candidates 5230888744865368244

MojoGrimoire.Comptime.Name.mentions 671269062050386370

MojoGrimoire.Comptime.callOpen 6283774684520785023

MojoGrimoire.Comptime.methodOpen 12836914816102769698

MojoGrimoire.Comptime.heldPlaceOf 9519380888181032709

MojoGrimoire.Comptime.indexOf 2110815061670274996

MojoGrimoire.Comptime.placeStep 951136026777077627

MojoGrimoire.Comptime.conforms 17970536078396594006

MojoGrimoire.Comptime.checkGivenOrigins 1117603015099257941
```
