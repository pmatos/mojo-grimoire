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
brackets: `arityMismatch`.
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

MojoGrimoire.Comptime.madeImplicitly 7415615409097244947

MojoGrimoire.Comptime.use 11629992049526254385

MojoGrimoire.Comptime.construct 8855728171880145987

MojoGrimoire.Comptime.initParams 2010043306244626006

MojoGrimoire.Comptime.firstOf 12556734406751666468

MojoGrimoire.Comptime.constructOpen 473362926141130314

MojoGrimoire.Comptime.candidates 3102624609596356333

MojoGrimoire.Comptime.Name.mentions 14277435913673417033

MojoGrimoire.Comptime.callOpen 16633661269878605781

MojoGrimoire.Comptime.methodOpen 12795278576433549372

MojoGrimoire.Comptime.staticOpen 12702596534917417053

MojoGrimoire.Comptime.isOpenMethod 8637304445111465955

MojoGrimoire.Comptime.methodCall 7353878740628226118

MojoGrimoire.Comptime.methodStep 6930180539072819291

MojoGrimoire.Comptime.heldPlaceOf 3711005676241469282

MojoGrimoire.Comptime.indexOf 2982238279517698996

MojoGrimoire.Comptime.placeStep 8158468255104307766

MojoGrimoire.Comptime.typeOrTraits? 2645138382988234399

MojoGrimoire.Comptime.conforms 833538801555278073

MojoGrimoire.Comptime.sameType 4937005135687455312

MojoGrimoire.Comptime.callStep 17064192218547530441

MojoGrimoire.Comptime.exprStep 6852739973419248882
```
