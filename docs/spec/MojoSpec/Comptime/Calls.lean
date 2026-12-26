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
arguments. One that is named with its origins, `V[origin_of(a)].make(p)`, has these. A member of a type that is itself a type constructs a value when it
is called, as in `Self.T()`. A function or a method that takes no parameters in
brackets has no brackets: `arityMismatch`, or `unexpectedKeyword` when they name
one. The index in `t.get[i]()` of a static tuple is a
constant. The numbers in the brackets of a method of vectors
may be constants or parameters.
A closure has no method that the program can name, and a member of one is a variable that it
captures by `var`. A constant or a parameter that is declared as a `StaticString`
has the method `unsafe_ptr` of that type, which a literal lacks.
:::

:::readable MojoGrimoire.Comptime.callStep MojoGrimoire.Comptime.exprStep
*Definition: reading an expression.* Each name of compile-time code in an
expression is replaced by what it stands for, and each call by one of the
declaration, or of the C function, that it runs. `external_call` with no
arguments after it is outside the subset. The rest of the expression stays as it is.
A call of a value whose `__call__` has parameters in brackets is read as the
call of that method. A function of the library that stands behind a name, such as the one that gives
`stderr`, is reached like any other.
The values in brackets of a function of `std.bit`, of `prefetch` and of an operation of an
`Atomic` are computed (`bracketCall?`, `orderingStep`).
`N^`, for a constant or a type `N`, is `transferFromConstant`, and
`conforms_to(T, S)` for a struct `S` is `traitConformance`.
In `V[Int, _](x)`, the call of a struct that takes an origin beside other parameters, only the
others choose the instance. The origins stay in the type of the value.
In a call that gives a size by keyword, such as `Dict[Key, Int](capacity=3)`, the type is read as anywhere else.
:::

```pins
MojoGrimoire.Comptime.staticOpen 14022642036024319863

MojoGrimoire.Comptime.methodCall 7673473721138266855

MojoGrimoire.Comptime.methodStep 15916519903881689828

MojoGrimoire.Comptime.callStep 13125257568611967000

MojoGrimoire.Comptime.exprStep 2228442521513248187
```
