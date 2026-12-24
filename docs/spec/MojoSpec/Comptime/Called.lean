import VersoManual
import MojoGrimoire.Comptime.Called
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Calls of a value with parameters in brackets: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.isOpenMethod MojoGrimoire.Comptime.calledStruct? MojoGrimoire.Comptime.calledValue?
*Rule: parameters of `__call__`.* When the struct of $`f` declares a `__call__`
with parameters in brackets, `f(x)` is the method call `f.__call__(x)`, whose
arguments give the parameters. `f[3](x)` is `f.__call__[3](x)` when the struct
has no `__getitem__`. When it has one, `f[3]` is that subscript, and its value
is called. A closure is called by its own rule, which passes the variables that it
refers to.
:::

```pins
MojoGrimoire.Comptime.isOpenMethod 5254724410592105657

MojoGrimoire.Comptime.calledStruct? 14074410418076994130

MojoGrimoire.Comptime.calledValue? 16095696348268000590
```
