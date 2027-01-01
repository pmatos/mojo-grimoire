import VersoManual
import MojoGrimoire.Comptime.OpenCalls
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Calls of open declarations: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.receiverMeaning
*Definition: what stands before the dot.* `V[origin_of(a)]` in `V[origin_of(a)].m(x)` is a type with
its origins.
:::

:::readable MojoGrimoire.Comptime.calleeParts MojoGrimoire.Comptime.openCallee MojoGrimoire.Comptime.inferThrough MojoGrimoire.Comptime.callFamily
*Rule: calling an open declaration.* A call infers what the brackets of its callee
leave open: `V[_, 2](3)`, or `g(x)` with `comptime g = f[3, _]`. The arguments come
before the default values. A constant with parameters is what it stands for, and
the arguments of the struct that it names tell its own parameters. A constant of any other
kind is no value until the brackets give its parameters: with `comptime c[n: Int]: Bool = n > 1`,
both `c(3)` and `c[3]()` are a `missingMethod`, since neither has a `__call__`. What stays open is
`noMatchingInit` for a type. `Deque(1, 2)` and `Counter("a")` take the type of their
elements from the first argument.
:::

:::readable MojoGrimoire.Comptime.staticOpen
*Rule: calling a static method.* In a call of a static method on a struct
without brackets, `Box.make(4)`, the parameters of the struct come from the
arguments. `Box.get(b)`, the call of a method that takes `self`, has those of `b`. One that is named with its origins, `V[origin_of(a)].make(p)`, has these. A struct
that the program does not have, or a method that it lacks, is an `unknownAttribute`.
:::

```pins
MojoGrimoire.Comptime.calleeParts 40152550270060130

MojoGrimoire.Comptime.openCallee 7972768601262378897

MojoGrimoire.Comptime.inferThrough 5040165315098598083

MojoGrimoire.Comptime.callFamily 11372924969113091553

MojoGrimoire.Comptime.receiverMeaning 11666259682274414262

MojoGrimoire.Comptime.staticOpen 8483159640798319350
```
