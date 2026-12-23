import VersoManual
import MojoGrimoire.Comptime.Expression
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Expressions of compile-time code: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.use
*Rule: using a constant in the running program.* A use of a constant makes a
fresh value of it where it stands. Only a value of a type that is copied
implicitly is made so. For any other type, such as a list, the use is
`notMaterializable`: the program writes `materialize[N]()`, or asks for what it needs at compile
time, `comptime (len(N))`. In compile-time code a constant is used without being
made. A variable of the running program has no value there.
:::

:::readable MojoGrimoire.Comptime.staticOpen MojoGrimoire.Comptime.isClosure MojoGrimoire.Comptime.callResult MojoGrimoire.Comptime.closureField? MojoGrimoire.Comptime.isOpenMethod MojoGrimoire.Comptime.methodCall MojoGrimoire.Comptime.methodStep
*Rule: calling a method.* A method may have parameters of its own, after
those of its struct: `p.m[3](x)`. In a call of a static method on a struct
without brackets, `Box.make(4)`, the parameters of the struct come from the
arguments. A member of a type that is itself a type constructs a value when it
is called, as in `Self.T()`. A closure
has no method that the program can name, and a member of one is a variable that it
captures by `var`.
:::

:::readable MojoGrimoire.Comptime.heldPlaceOf MojoGrimoire.Comptime.indexOf MojoGrimoire.Comptime.placeStep
*Definition: places.* A place that starts at a constant is a part of the value
made for the use. An element of a tuple needs an index known at compile time:
a literal, a constant or a parameter. A type that takes no parameters has no
brackets: `arityMismatch`.
:::

:::readable MojoGrimoire.Comptime.typeOrTraits? MojoGrimoire.Comptime.conforms MojoGrimoire.Comptime.sameType
*Rule: questions about types.* `conforms_to(T, K & L)` holds when the type
`T` has the traits `K` and `L`, and `T == U` when they are one type. For a type
parameter the first is known only when its bounds give the trait, and the
second only when both sides are the same. Otherwise the answer is a condition
that a claim or a `comptime if` may decide.
:::

:::readable MojoGrimoire.Comptime.clauseStep
*Rule: comprehensions.* A name that a comprehension binds hides a constant or a
parameter of the same name within it. A comprehension in compile-time code is
outside this semantics.
:::

:::readable MojoGrimoire.Comptime.calleesOf MojoGrimoire.Comptime.methodsOf MojoGrimoire.Comptime.callStep MojoGrimoire.Comptime.exprStep
*Definition: reading an expression.* Each name of compile-time code in an
expression is replaced by what it stands for, and each call by one of the
declaration that it runs. The rest of the expression stays as it is.
`N^`, for a constant or a type `N`, is `transferFromConstant`.
:::

```pins

MojoGrimoire.Comptime.use 16201131040020912536

MojoGrimoire.Comptime.staticOpen 17806986518922509293

MojoGrimoire.Comptime.isOpenMethod 5254724410592105657

MojoGrimoire.Comptime.methodCall 1804808891916941223

MojoGrimoire.Comptime.methodStep 8442296851327400843

MojoGrimoire.Comptime.heldPlaceOf 9519380888181032709

MojoGrimoire.Comptime.indexOf 2110815061670274996

MojoGrimoire.Comptime.placeStep 18348375104758560199

MojoGrimoire.Comptime.typeOrTraits? 15226024425554858219

MojoGrimoire.Comptime.conforms 5787384768636017551

MojoGrimoire.Comptime.sameType 11876443661277083607

MojoGrimoire.Comptime.callStep 3108506906090232069

MojoGrimoire.Comptime.exprStep 8900781159651623265

MojoGrimoire.Comptime.isClosure 2129297241568048782

MojoGrimoire.Comptime.callResult 16989312695583261484

MojoGrimoire.Comptime.closureField? 699758679698597891

MojoGrimoire.Comptime.calleesOf 3130030537423448151

MojoGrimoire.Comptime.methodsOf 7106894086152585599

MojoGrimoire.Comptime.clauseStep 10593170892653091623
```
