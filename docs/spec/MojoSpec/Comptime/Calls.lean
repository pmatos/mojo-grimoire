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
MojoGrimoire.Comptime.staticOpen 5426593361782556384

MojoGrimoire.Comptime.isOpenMethod 5254724410592105657

MojoGrimoire.Comptime.methodCall 4778272743021267276

MojoGrimoire.Comptime.methodStep 1199522886708483303

MojoGrimoire.Comptime.callStep 3057682516549566421

MojoGrimoire.Comptime.exprStep 7232014491495707128

MojoGrimoire.Comptime.rebound? 5396950023555855006
```
