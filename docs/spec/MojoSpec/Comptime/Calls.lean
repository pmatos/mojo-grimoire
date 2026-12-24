import VersoManual
import MojoGrimoire.Comptime.Calls
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Calls and other expressions of compile time: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.staticOpen MojoGrimoire.Comptime.methodCall MojoGrimoire.Comptime.methodStep
*Rule: calling a method.* In a call of a static method on a struct
without brackets, `Box.make(4)`, the parameters of the struct come from the
arguments. A member of a type that is itself a type constructs a value when it
is called, as in `Self.T()`. The index in `t.get[i]()` of a static tuple is a
constant. The numbers in the brackets of a method of vectors
may be constants or parameters. A method that doubles or halves a number of
lanes that is not known, such as `join`, is outside the subset.
A closure has no method that the program can name, and a member of one is a variable that it
captures by `var`. A constant or a parameter that is declared as a `StaticString`
has the method `unsafe_ptr` of that type, which a literal lacks.
:::

:::readable MojoGrimoire.Comptime.reboundNumber MojoGrimoire.Comptime.rebindCall?
*Rule: `rebind`.* `rebind[T](x)` is `x`, for a type `T` that `x` has. It lets a
declaration use what is known of a parameter: below
`comptime if dt == DType.int8`, a `Scalar[dt]` is an `Int8` only through
`rebind[Int8](x)`. For another type it is `typeMismatch`, in the calls that
reach it. `rebind` of a value that is no number is outside the subset.
:::

:::readable MojoGrimoire.Comptime.clauseStep
*Rule: comprehensions.* A name that a comprehension binds hides a constant or a
parameter of the same name within it. A comprehension in compile-time code is
outside this semantics.
:::

:::readable MojoGrimoire.Comptime.calleesOf MojoGrimoire.Comptime.methodsOf MojoGrimoire.Comptime.callStep MojoGrimoire.Comptime.exprStep
*Definition: reading an expression.* Each name of compile-time code in an
expression is replaced by what it stands for, and each call by one of the
declaration, or of the C function, that it runs. `external_call` with no
arguments after it is outside the subset. The rest of the expression stays as it is.
A call of a value whose `__call__` has parameters in brackets is read as the
call of that method. A function of the library that stands behind a name, such as the one that gives
`stderr`, is reached like any other.
`N^`, for a constant or a type `N`, is `transferFromConstant`, and
`conforms_to(T, S)` for a struct `S` is `traitConformance`.
In `V[Int, _](x)`, the call of a struct that takes an origin beside other parameters, only the
others choose the instance. The origins stay in the type of the value.
:::

```pins
MojoGrimoire.Comptime.staticOpen 6583557916833067845


MojoGrimoire.Comptime.methodCall 701295970959319541

MojoGrimoire.Comptime.methodCall 17275435666318980640

MojoGrimoire.Comptime.methodStep 9482083525546564384


MojoGrimoire.Comptime.callStep 16189169431413429377

MojoGrimoire.Comptime.callStep 14400180843337886963

MojoGrimoire.Comptime.exprStep 9936248447219579435


MojoGrimoire.Comptime.rebindCall? 5252697553009210680

MojoGrimoire.Comptime.clauseStep 10593170892653091623

MojoGrimoire.Comptime.calleesOf 3130030537423448151

MojoGrimoire.Comptime.methodsOf 7106894086152585599

MojoGrimoire.Comptime.reboundNumber 2043002136714030451


```
