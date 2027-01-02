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
A parameter in brackets that is itself such a function is no value there, a `typeMismatch`, and neither is a function one of whose parameters in brackets is a function, nor a constant declared with a `thin` type.
The function keeps what a struct asks of the parameters that an argument leaves open, as in `def k(x: B[_])`.
:::

:::readable MojoGrimoire.Comptime.throughType MojoGrimoire.Comptime.throughFunction MojoGrimoire.Comptime.throughValue MojoGrimoire.Comptime.typeFormals MojoGrimoire.Comptime.bracketsFor?
*Rule: names and default values of such a call.* `f[w=2](a=3)` names the parameters as the function type does, by their order there. A default value of the
type stands where the call gives none, and none of the function given does. It may name the parameters before it. The markers `*` and `/` are those of the type.
A constant declared with such a type is called in this way too.
:::

:::readable MojoGrimoire.Comptime.namedFunctionTy? MojoGrimoire.Comptime.typeAsBound
*Rule: the type of a function in brackets.* Where a function type bounds the parameter `F`, `app[type_of(k)](k)` gives
`F` the type that the value `k` has when it is passed for `F`.
:::

```pins
MojoGrimoire.Comptime.openValue? 16591806376603426094

MojoGrimoire.Comptime.openArgument? 17963221700682392264

MojoGrimoire.Comptime.openDefault 7363007326511621816

MojoGrimoire.Comptime.throughType 1557104204463918705

MojoGrimoire.Comptime.throughFunction 4639540261704348153

MojoGrimoire.Comptime.throughValue 1538794661386988432

MojoGrimoire.Comptime.bracketsFor? 10998616735892851493

MojoGrimoire.Comptime.typeFormals 564486455812663530

MojoGrimoire.Comptime.namedFunctionTy? 12657558430978544564

MojoGrimoire.Comptime.typeAsBound 18366743910058974041
```
