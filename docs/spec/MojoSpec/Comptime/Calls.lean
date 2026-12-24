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
is called, as in `Self.T()`. The index in `t.get[i]()` of a static tuple is a
constant. The numbers in the brackets of a method of vectors
may be constants or parameters. A method that doubles or halves a number of
lanes that is not known, such as `join`, is outside the subset.
A closure has no method that the program can name, and a member of one is a variable that it
captures by `var`.
:::

:::readable MojoGrimoire.Comptime.rebound?
*Rule: `rebind`.* `rebind[T](x)` is `x`, for a type `T` that `x` has. It lets a
declaration use what is known of a parameter: below
`comptime if dt == DType.int8`, a `Scalar[dt]` is an `Int8` only through
`rebind[Int8](x)`. For another type it is `typeMismatch`, in the calls that
reach it. A vector can be such a value too, as in `rebind[SIMD[DType.int8, 4]](x)`
below `comptime if n == 4`. `rebind` of a value that is neither a number, a `Bool` nor
a vector is outside the subset.
:::

:::readable MojoGrimoire.Comptime.clauseStep
*Rule: comprehensions.* A name that a comprehension binds hides a constant or a
parameter of the same name within it. A comprehension in compile-time code is
outside this semantics.
:::

:::readable MojoGrimoire.Comptime.casesNamed? MojoGrimoire.Comptime.casePattern?
*Rule: a pattern that names its type.* `case B[Int].full(x)`, `case B.full(x)`
and in a method of the type `case Self.full(x)` name the same case. The
arguments in brackets are not compared with those of the subject.
:::

:::readable MojoGrimoire.Comptime.calleesOf MojoGrimoire.Comptime.methodsOf MojoGrimoire.Comptime.callStep MojoGrimoire.Comptime.exprStep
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

MojoGrimoire.Comptime.methodCall 6439454295770476936

MojoGrimoire.Comptime.methodStep 1199522886708483303

MojoGrimoire.Comptime.callStep 7896919438740288056

MojoGrimoire.Comptime.exprStep 8154025094164391311

MojoGrimoire.Comptime.rebound? 4871825717312308194

MojoGrimoire.Comptime.clauseStep 10593170892653091623
MojoGrimoire.Comptime.calleesOf 3130030537423448151
MojoGrimoire.Comptime.methodsOf 7106894086152585599

MojoGrimoire.Comptime.casesNamed? 3792401574889839585

MojoGrimoire.Comptime.casePattern? 12167205933051664781
```
