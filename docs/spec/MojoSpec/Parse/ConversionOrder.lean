import VersoManual
import MojoGrimoire.Parse.ConversionOrder
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "When arguments are converted" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.TyEnv.waits MojoGrimoire.Parse.TyEnv.indicesWait MojoGrimoire.Parse.TyEnv.convertsArg MojoGrimoire.Parse.hasConversions
*Rule: arguments come before conversions.* A call evaluates all of its
arguments, in the order of the text, before it converts the first one. Then
it runs the conversions, in the order of its parameters. So in
`f(e(1), e(2))`, where both arguments convert, both calls of `e` run before
either conversion, and `f(b=e(1), a=e(2))` runs `e(1)` first and converts
the value of `a` first. An operator that calls a method is such a call too: in
`e(1) + e(2)` both calls of `e` run before the left operand converts for a
reflected method. An element of a list or a tuple literal converts as soon
as it is evaluated. Several indices of a subscript convert once all of them are
evaluated. The arguments are also evaluated first when a getter waits
for one of them (see when a field of a subscript is read).
:::

:::readable MojoGrimoire.Parse.constantTurns
*Rule: constants come after conversions.* The constants among the arguments and
the default values are made once every other argument is evaluated and
converted, in the order of their parameters. In `f(1, N, 6)`, where `1` and `6`
convert, both conversions come before the value of `N` is made, and that value
dies first.
:::

:::readable MojoGrimoire.Parse.TyEnv.storedAs
*Rule: storing a converted value.* In `q[i] = v`, where a struct has a getter
and a setter, `v` first takes the type that the getter gives. Then the setter
is called, which converts its arguments in order. When both give and take a
struct `C`, `v` is converted before `i`, and before each of several indices. When the getter gives an
$`\mathsf{Int}`, `v` must be one, and is converted to `C` after `i`:
`q[i] = C(4)` is then $`\mathsf{typeMismatch}`.
:::

```pins

MojoGrimoire.Parse.TyEnv.waits 11560052304899524003

MojoGrimoire.Parse.TyEnv.convertsArg 8715278270191249173

MojoGrimoire.Parse.hasConversions 408383929183260023

MojoGrimoire.Parse.TyEnv.storedAs 17359516858778935407

MojoGrimoire.Parse.constantTurns 5316265460817126126

MojoGrimoire.Parse.TyEnv.indicesWait 10573153853801108696
```
