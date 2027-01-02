import VersoManual
import MojoGrimoire.Comptime.RefusedCalls
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Calls that nothing takes: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.refusedBrackets MojoGrimoire.Comptime.refusedMethodBrackets
*Rule: brackets on a name that takes none.* When the name is one of several functions with
no parameters in brackets, `f[3](x)` is `noMatchingInit`, and for methods
`noMatchingMethod`, after the errors of the arguments. When it is the only one, the
error is `arityMismatch`, or `unexpectedKeyword` when the brackets name a parameter. It is `arityMismatch` too
for a value whose type the function type `def(Int) -> Int` bounds.
:::

:::readable MojoGrimoire.Comptime.standsForValues MojoGrimoire.Comptime.lackedByValues
*Rule: the values of `*ns: X`.* A parameter `*ns: X` in brackets has a length, elements,
a loop and a text. It has no `in` and no `==`, which are `missingMethod`, and
initializes no `List`, which is `noMatchingInit`.
:::

:::readable MojoGrimoire.Comptime.openFunctions MojoGrimoire.Comptime.refusedOperator
*Rule: an operator with the name of a function.* A function with parameters in brackets has no
type before they are given, so its name is an operand of no operator. On the left, a single
function `g` has no operators: `g + 1` is `missingMethod`, and `g and True` lacks `__bool__`. On the right, the
error is that of the left side's method: `noMatchingMethod` when it has several, as for a
literal, for `**`, for the equality of a `String` and for a struct that declares several, and
`typeMismatch` when it has one. The name may stand for several functions there.
:::

:::readable MojoGrimoire.Comptime.needsDictionary
*Rule: `**k` in a constant.* The value of a constant cannot be the call of a function
with `**k`, which is `valueAsType`, though a function that it calls may call one:

```
def f(var **k: Int) -> Int: return len(k)
def g() -> Int: return f(a=1)

comptime n = g()
comptime m = f(a=1)  # error
```
:::

```pins
MojoGrimoire.Comptime.refusedBrackets 3385044667559710619

MojoGrimoire.Comptime.refusedMethodBrackets 3929814214059721768

MojoGrimoire.Comptime.standsForValues 9566607409057908065

MojoGrimoire.Comptime.lackedByValues 1276744575171773606

MojoGrimoire.Comptime.needsDictionary 12555000467972270183

MojoGrimoire.Comptime.openFunctions 8991774105580301327

MojoGrimoire.Comptime.refusedOperator 14561477142878728269
```
