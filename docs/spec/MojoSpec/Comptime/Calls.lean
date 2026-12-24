import VersoManual
import MojoGrimoire.Comptime.Calls
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Calls and other expressions of compile time: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.staticOpen MojoGrimoire.Comptime.isOpenMethod MojoGrimoire.Comptime.methodCall MojoGrimoire.Comptime.methodStep
*Rule: calling a method.* In a call of a static method on a struct
without brackets, `Box.make(4)`, the parameters of the struct come from the
arguments. A member of a type that is itself a type constructs a value when it
is called, as in `Self.T()`. The numbers in the brackets of a method of vectors
may be constants or parameters. A method that doubles or halves a number of
lanes that is not known, such as `join`, is outside the subset.
:::

:::readable MojoGrimoire.Comptime.calleeParts MojoGrimoire.Comptime.openCallee MojoGrimoire.Comptime.inferThrough MojoGrimoire.Comptime.callFamily
*Rule: calling an open declaration.* A call infers what the brackets of its callee
leave open: `V[_, 2](3)`, or `g(x)` with `comptime g = f[3, _]`. The arguments come
before the default values. A constant with parameters is what it stands for, and
the arguments of the struct that it names tell its own parameters. What stays open is
`noMatchingInit` for a type.
:::

:::readable MojoGrimoire.Comptime.rebound?
*Rule: `rebind`.* `rebind[T](x)` is `x`, for a type `T` that `x` has. It lets a
declaration use what is known of a parameter: below
`comptime if dt == DType.int8`, a `Scalar[dt]` is an `Int8` only through
`rebind[Int8](x)`. For another type it is `typeMismatch`, in the calls that
reach it. `rebind` of a value that is no number is outside the subset.
:::

:::readable MojoGrimoire.Comptime.callStep MojoGrimoire.Comptime.exprStep
*Definition: reading an expression.* Each name of compile-time code in an
expression is replaced by what it stands for, and each call by one of the
declaration, or of the C function, that it runs. `external_call` with no
arguments after it is outside the subset. The rest of the expression stays as it is.
A function of the library that stands behind a name, such as the one that gives
`stderr`, is reached like any other.
`N^`, for a constant or a type `N`, is `transferFromConstant`.
:::

```pins
MojoGrimoire.Comptime.staticOpen 2723312884946095779

MojoGrimoire.Comptime.isOpenMethod 5254724410592105657

MojoGrimoire.Comptime.methodCall 18407821076801867722

MojoGrimoire.Comptime.methodStep 9482083525546564384

MojoGrimoire.Comptime.callStep 5751076251216245802

MojoGrimoire.Comptime.exprStep 7172260809505634732

MojoGrimoire.Comptime.rebound? 5396950023555855006

MojoGrimoire.Comptime.calleeParts 14279428244442753077

MojoGrimoire.Comptime.openCallee 17757464299493765685

MojoGrimoire.Comptime.inferThrough 5588332463026169502

MojoGrimoire.Comptime.callFamily 11035928025060906215
```
