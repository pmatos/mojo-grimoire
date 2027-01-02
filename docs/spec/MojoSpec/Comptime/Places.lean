import VersoManual
import MojoGrimoire.Comptime.Places
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Places in compile-time code" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.partCall MojoGrimoire.Comptime.openRead? MojoGrimoire.Comptime.readPart?
*Rule: a getter or a setter with parameters in brackets.* `q[i]` runs the declaration of
`__getitem__` that fits best, and `q[i] = e` that of `__setitem__`, as a call of the method
by name does. The index and the value give the parameters. The same holds for an
attribute. A declaration whose `where` is false is not among those that may fit. When none of several fits, the error is `noMatchingMethod`. A closure with parameters in brackets is only called: `f[3]` by itself is
`unsupportedBoundMethod`. The name of a method that nothing calls, `x.m`, is no part of `x` but a name without a value.
:::

:::readable MojoGrimoire.Comptime.isVariantType MojoGrimoire.Comptime.heldPlaceOf MojoGrimoire.Comptime.indexOf MojoGrimoire.Comptime.packPart? MojoGrimoire.Comptime.chosenOperand MojoGrimoire.Comptime.computedIndex? MojoGrimoire.Comptime.placeStep
*Definition: places.* A place that starts at a constant is a part of the value
made for the use. An element of a tuple needs an index known at compile time:
a literal, a constant, a parameter, or an expression of these, which is evaluated when
the program is compiled. Where the index calls a function, as in `t[f(1)]`, the type of
the element is known only if all elements have one type. Otherwise nothing can be done with
the element, as with one past the end: printing it is `notPrintable`, copying it
`implicitCopy`, a member of it `unknownAttribute`, an operator on it `missingMethod`, and a
value for it a `typeMismatch`. Brackets after a constant of a struct with a
`__getitem__` are a subscript of its value. The index of a variant is a type. A type
that takes no parameters has no brackets: `arityMismatch`. The name of a type or
a trait where a place is expected stays that name, and `S.m` is the method `m` of the
struct `S` as a value. The two parts of a
pack of registers are values and no places. An index that is only known when the
program runs is `valueAsType` there, and what another index gives has a type
without operations.
:::

```pins
MojoGrimoire.Comptime.partCall 13793635316268968782

MojoGrimoire.Comptime.readPart? 13667450907525241015

MojoGrimoire.Comptime.isVariantType 10844200516059690277

MojoGrimoire.Comptime.heldPlaceOf 9519380888181032709

MojoGrimoire.Comptime.indexOf 1291057129675267487

MojoGrimoire.Comptime.packPart? 14139416083291656177

MojoGrimoire.Comptime.placeStep 13327188215999900897

MojoGrimoire.Comptime.chosenOperand 6035968546418735630

MojoGrimoire.Comptime.computedIndex? 16635524550192648970

MojoGrimoire.Comptime.openRead? 18367050160632158785

```
