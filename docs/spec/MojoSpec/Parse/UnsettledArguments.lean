import VersoManual
import MojoGrimoire.Parse.UnsettledArguments
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The name of several functions as an argument: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.takesAnyFirst MojoGrimoire.Parse.takesNoneSecond MojoGrimoire.Parse.changesFirst MojoGrimoire.Parse.TyEnv.unsettledCall?
*Rule: several functions given to the library.* A parameter that takes its type from the
argument cannot tell which function the name means, so `abs(ko)` and `Optional(ko)` are
`ambiguousCall`, as is `raise ko` inside `try`. A function that is declared several times
and takes no function second, such as `max`, has no form that fits `max(1, ko)`. Neither does an initializer of `Dict` fit
`Dict(ko)`. The name is no place, so `swap(ko, x)` can't change it. A method of a value named without
a call has a rule of its own.
:::

:::readable MojoGrimoire.Parse.unsettledElement MojoGrimoire.Parse.namesSeveral
*Rule: several functions in a literal.* Among elements of which no type is expected, the
name of several functions is `ambiguousCall`, but a method of a value has its own error.
:::

```pins
MojoGrimoire.Parse.takesAnyFirst 10490561439984398077

MojoGrimoire.Parse.takesNoneSecond 10002983735470760325

MojoGrimoire.Parse.changesFirst 6879167583408767728

MojoGrimoire.Parse.TyEnv.unsettledCall? 12073233943429490968

MojoGrimoire.Parse.unsettledElement 15403350161682652637

MojoGrimoire.Parse.namesSeveral 1689144774127164517
```
