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
error is `arityMismatch`, or `unexpectedKeyword` when the brackets name a parameter.
:::

:::readable MojoGrimoire.Comptime.standsForValues MojoGrimoire.Comptime.lackedByValues MojoGrimoire.Comptime.operatorOnValues
*Rule: the values of `*ns: X`.* A parameter `*ns: X` in brackets has a length, elements,
a loop and a text. It has no `in` and no `==`, which are `missingMethod`, and
initializes no `List`, which is `noMatchingInit`.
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
MojoGrimoire.Comptime.refusedBrackets 16864156181161765703

MojoGrimoire.Comptime.refusedMethodBrackets 3929814214059721768

MojoGrimoire.Comptime.standsForValues 9566607409057908065

MojoGrimoire.Comptime.lackedByValues 1276744575171773606

MojoGrimoire.Comptime.needsDictionary 12555000467972270183

MojoGrimoire.Comptime.operatorOnValues 6311553179255890778
```
