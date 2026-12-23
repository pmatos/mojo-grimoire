import VersoManual
import MojoGrimoire.Parse.ConversionOrder
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "When arguments are converted" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.TyEnv.waits MojoGrimoire.Parse.TyEnv.convertsArg MojoGrimoire.Parse.hasConversions
*Rule: arguments come before conversions.* A call evaluates all of its
arguments, in the order of the text, before it converts the first one. Then
it runs the conversions, in the order of its parameters. So in
`f(e(1), e(2))`, where both arguments convert, both calls of `e` run before
either conversion, and `f(b=e(1), a=e(2))` runs `e(1)` first and converts
the value of `a` first. An element of a list or a tuple literal converts as soon
as it is evaluated.
:::

:::readable MojoGrimoire.Parse.TyEnv.inert MojoGrimoire.Parse.TyEnv.settled
*Definition: an argument that does nothing.* A constant does nothing before
the call that takes it. Nor does a place found without a call, which is read
when its value is converted, borrowed or copied. So a conversion of `x` sees
what a later argument assigned to `x`.
:::

:::readable MojoGrimoire.Parse.TyEnv.storedAs
*Rule: storing a converted value.* In `q[i] = v`, where a struct has a getter
and a setter, `v` first takes the type that the getter gives. Then the setter
is called, which converts its arguments in order. When both give and take a
struct `C`, `v` is converted before `i`. When the getter gives an
$`\mathsf{Int}`, `v` must be one, and is converted to `C` after `i`:
`q[i] = C(4)` is then $`\mathsf{typeMismatch}`.
:::

```pins

MojoGrimoire.Parse.TyEnv.waits 18233532868398847364

MojoGrimoire.Parse.TyEnv.convertsArg 7641857382045312210

MojoGrimoire.Parse.hasConversions 12098295389633988016

MojoGrimoire.Parse.TyEnv.inert 12211700603324008324

MojoGrimoire.Parse.TyEnv.settled 8412468486505556754

MojoGrimoire.Parse.TyEnv.storedAs 11624671940490425796
```
