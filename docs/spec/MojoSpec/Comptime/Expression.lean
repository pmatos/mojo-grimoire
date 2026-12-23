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
made. A variable of the running program has no value there. A constant that
holds a type gives the running program the value that the name of the type is.
:::

:::readable MojoGrimoire.Comptime.construct MojoGrimoire.Comptime.initParams MojoGrimoire.Comptime.firstOf MojoGrimoire.Comptime.constructOpen
*Rule: constructing a struct with parameters.* `Box[Int](1)` constructs a
value of the instance `Box[Int]`. In `Box(1)` the parameters come from the
arguments, by the first initializer that they fit. When none fits, it is
`noMatchingInit`.
:::

:::readable MojoGrimoire.Comptime.candidates MojoGrimoire.Comptime.Name.mentions MojoGrimoire.Comptime.callOpen
*Rule: calling a function with parameters.* A call runs the instance that its
parameters name. Of several functions with one name it runs the first whose
parameters and claims fit, and it is `ambiguousCall` when two with the same
parameters do. An argument of the wrong type is reported before a parameter
that has no value, and before a claim that does not hold.
:::

:::readable MojoGrimoire.Comptime.methodOpen MojoGrimoire.Comptime.staticOpen MojoGrimoire.Comptime.isOpenMethod MojoGrimoire.Comptime.methodCall MojoGrimoire.Comptime.methodStep
*Rule: calling a method.* A method may have parameters of its own, after
those of its struct: `p.m[3](x)`. In a call of a static method on a struct
without brackets, `Box.make(4)`, the parameters of the struct come from the
arguments. A member of a type that is itself a type constructs a value when it
is called, as in `Self.T()`.
:::

:::readable MojoGrimoire.Comptime.heldPlaceOf MojoGrimoire.Comptime.indexOf MojoGrimoire.Comptime.placeStep
*Definition: places.* A place that starts at a constant is a part of the value
made for the use. An element of a tuple needs an index known at compile time:
a literal, a constant or a parameter. A type that takes no parameters has no
brackets: `arityMismatch`. The name of a type or a trait where a place is
expected stays that name.
:::

:::readable MojoGrimoire.Comptime.typeOrTraits? MojoGrimoire.Comptime.conforms MojoGrimoire.Comptime.sameType
*Rule: questions about types.* `conforms_to(T, K & L)` holds when the type
`T` has the traits `K` and `L`, and `T == U` when they are one type. For a type
parameter the first is known only when its bounds give the trait, and the
second only when both sides are the same. Otherwise the answer is a condition
that a claim or a `comptime if` may decide.
:::

:::readable MojoGrimoire.Comptime.callStep MojoGrimoire.Comptime.exprStep
*Definition: reading an expression.* Each name of compile-time code in an
expression is replaced by what it stands for, and each call by one of the
declaration that it runs. The rest of the expression stays as it is.
`N^`, for a constant or a type `N`, is `transferFromConstant`.
:::

```pins

MojoGrimoire.Comptime.madeImplicitly 10188024735085308621

MojoGrimoire.Comptime.use 7470185403791182908

MojoGrimoire.Comptime.construct 17510433594016720117

MojoGrimoire.Comptime.initParams 10998478855249267369

MojoGrimoire.Comptime.firstOf 70696862025112287

MojoGrimoire.Comptime.constructOpen 3346888053365640899

MojoGrimoire.Comptime.candidates 5230888744865368244

MojoGrimoire.Comptime.Name.mentions 671269062050386370

MojoGrimoire.Comptime.callOpen 4356984364945332009

MojoGrimoire.Comptime.methodOpen 4394400355711834669

MojoGrimoire.Comptime.staticOpen 17806986518922509293

MojoGrimoire.Comptime.isOpenMethod 5254724410592105657

MojoGrimoire.Comptime.methodCall 13583674787683609565

MojoGrimoire.Comptime.methodStep 8442296851327400843

MojoGrimoire.Comptime.heldPlaceOf 9519380888181032709

MojoGrimoire.Comptime.indexOf 2110815061670274996

MojoGrimoire.Comptime.placeStep 7050925520147139548

MojoGrimoire.Comptime.typeOrTraits? 15226024425554858219

MojoGrimoire.Comptime.conforms 5787384768636017551

MojoGrimoire.Comptime.sameType 11876443661277083607

MojoGrimoire.Comptime.callStep 10579308021901457169

MojoGrimoire.Comptime.exprStep 14464773263490318022
```
