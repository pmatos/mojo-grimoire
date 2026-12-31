import VersoManual
import MojoGrimoire.Comptime.OpenValues
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Functions with brackets as values: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.openValue? MojoGrimoire.Comptime.openArgument? MojoGrimoire.Comptime.openDefault
*Rule: a generic function as an argument.* Where a function type with parameters in brackets bounds the type of a parameter, a function with parameters in brackets is a value: one that
holds nothing, whose call runs the function. The body is made for each value of the brackets that is used, with its own errors.
A parameter in brackets that is itself such a function is no value there, a `typeMismatch`, and neither is a function one of whose parameters in brackets is a function.
:::

:::readable MojoGrimoire.Comptime.throughType MojoGrimoire.Comptime.throughFunction MojoGrimoire.Comptime.throughValue MojoGrimoire.Comptime.argumentsFor? MojoGrimoire.Comptime.bracketsFor?
*Rule: names and default values of such a call.* `f[w=2](a=3)` names the parameters as the function type does, by their order there. A default value of the
type stands where the call gives none, and none of the function given does. It may name the parameters before it. The markers `*` and `/` are those of the type.
:::

```pins
MojoGrimoire.Comptime.openValue? 12938709416278268995

MojoGrimoire.Comptime.openArgument? 12138007008566345878

MojoGrimoire.Comptime.openDefault 7363007326511621816

MojoGrimoire.Comptime.throughType 18259882543280333343

MojoGrimoire.Comptime.throughFunction 9370689731242711153

MojoGrimoire.Comptime.throughValue 17754680654364743913

MojoGrimoire.Comptime.argumentsFor? 807690782786741175

MojoGrimoire.Comptime.bracketsFor? 14639211491336193662
```
