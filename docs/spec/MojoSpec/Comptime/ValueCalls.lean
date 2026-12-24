import VersoManual
import MojoGrimoire.Comptime.ValueCalls
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Calls of values: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.isOpenClosure MojoGrimoire.Comptime.callValueAt MojoGrimoire.Comptime.isClosure MojoGrimoire.Comptime.callResult MojoGrimoire.Comptime.closureField?
*Rule: calling a value.* A call of a value runs the function that it is, or the
`__call__` of its type. A closure with parameters in brackets takes them where it
is called: `f[3](x)`. What a call or a `lambda` gives can be called too, and so
can a field that holds a closure.
:::

```pins

MojoGrimoire.Comptime.isOpenClosure 15534344439051616240

MojoGrimoire.Comptime.callValueAt 10209841830566074273

MojoGrimoire.Comptime.isClosure 2129297241568048782

MojoGrimoire.Comptime.callResult 16989312695583261484

MojoGrimoire.Comptime.closureField? 699758679698597891
```
