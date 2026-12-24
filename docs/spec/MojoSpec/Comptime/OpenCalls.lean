import VersoManual
import MojoGrimoire.Comptime.OpenCalls
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Calls of open declarations: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.calleeParts MojoGrimoire.Comptime.openCallee MojoGrimoire.Comptime.inferThrough MojoGrimoire.Comptime.constructAll MojoGrimoire.Comptime.callFamily
*Rule: calling an open declaration.* A call infers what the brackets of its callee
leave open: `V[_, 2](3)`, or `g(x)` with `comptime g = f[3, _]`. The arguments come
before the default values. A constant with parameters is what it stands for, and
the arguments of the struct that it names tell its own parameters. What stays open is
`noMatchingInit` for a type.
:::

```pins
MojoGrimoire.Comptime.calleeParts 14279428244442753077

MojoGrimoire.Comptime.openCallee 7462538509085618067

MojoGrimoire.Comptime.inferThrough 5588332463026169502

MojoGrimoire.Comptime.constructAll 15754900266606534026

MojoGrimoire.Comptime.callFamily 3198558035835955638
```
