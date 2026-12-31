import VersoManual
import MojoGrimoire.Comptime.ValueCalls
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Calls of values: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.callValueAt MojoGrimoire.Comptime.callResult MojoGrimoire.Comptime.closureField?
*Rule: calling a value.* A call of a value runs the function that it is, or the
`__call__` of its type. A closure with parameters in brackets takes them where it
is called: `f[3](x)`. What a call or a `lambda` gives can be called too, and so
can a field that holds a closure.
:::

:::readable MojoGrimoire.Comptime.withMutClosures
*Rule: a closure given to a `mut` parameter.* One that is made in the call, as a `lambda` is, is a variable of its own there, which the call may
change.
:::

:::readable MojoGrimoire.Comptime.callNamed
*Rule: calling a constant of a function type with brackets.* With `comptime k: def[w: Int](x: Int) thin -> Int where w > 0 = f`, a call
of `k` follows this type and not the declaration of `f`: its names, its default values, its claims and its `raises`.
:::

```pins
MojoGrimoire.Comptime.callValueAt 11992303102840006628

MojoGrimoire.Comptime.callResult 2931838865019050005

MojoGrimoire.Comptime.closureField? 699758679698597891

MojoGrimoire.Comptime.withMutClosures 17169782366883490903

MojoGrimoire.Comptime.callNamed 9249026359517217502
```
