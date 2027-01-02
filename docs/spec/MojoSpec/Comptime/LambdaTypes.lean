import VersoManual
import MojoGrimoire.Comptime.LambdaTypes
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The types of a function without a name: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.isUntyped MojoGrimoire.Comptime.leavesTypes MojoGrimoire.Comptime.withTypes MojoGrimoire.Comptime.functionConstant? MojoGrimoire.Comptime.withNamedFunctions MojoGrimoire.Comptime.boundType
*Rule: the types that a function type gives.* `lambda (a): e` takes the types that it
leaves out from the function type that is expected: also the convention of each parameter, the result, and
whether it raises. It has as many parameters as that type, or it takes nothing. The type expected is that of the parameter that
it is an argument for, or the function type that bounds this type.
A `comptime` name for a function type is that type everywhere. In a conditional value and in a list each `lambda` takes them.
:::

:::readable MojoGrimoire.Comptime.openText? MojoGrimoire.Comptime.withOpenTypes MojoGrimoire.Comptime.withNames
*Rule: the types that a function type with brackets gives.* `lambda [n](x): e` takes the types and the bounds of its parameters in
brackets too, by position, whatever their names. It has as many parameters in brackets as the text of the type writes, or it takes
nothing.
:::

:::readable MojoGrimoire.Comptime.typedDefault MojoGrimoire.Comptime.typedDefaults MojoGrimoire.Comptime.typedSig MojoGrimoire.Comptime.typedHead MojoGrimoire.Comptime.signatureOf MojoGrimoire.Comptime.withDefaultLambdas
*Rule: a function without a name as a default value.* The parameters and the result of the `lambda` in
`def f(a: Int, g: def(Int) thin -> Int = lambda x: x + 1)` have the types that the parameter `g` gives. So have
those of one that is the default value of a parameter in brackets, or of an argument of a method or of a function inside another.
When the type of the parameter is a parameter `F` in brackets, the function type that bounds `F` gives them, and a call that gives no
argument takes the type of the `lambda` for `F`.
:::

:::readable MojoGrimoire.Comptime.usesName
*Definition: the names in a `lambda`.* An expression names what its text does, and what the types that a `lambda` in it writes do.
:::

```pins
MojoGrimoire.Comptime.withTypes 7548411102362999568

MojoGrimoire.Comptime.functionConstant? 7895669051878271184
MojoGrimoire.Comptime.withNamedFunctions 11510869198014592381

MojoGrimoire.Comptime.boundType 3608058673732990294

MojoGrimoire.Comptime.openText? 10511293695253586435

MojoGrimoire.Comptime.withOpenTypes 3905335788928819686

MojoGrimoire.Comptime.withNames 3640020111782439259

MojoGrimoire.Comptime.typedDefault 6945421114719421681

MojoGrimoire.Comptime.typedDefaults 17258149989317116274

MojoGrimoire.Comptime.typedSig 15491446801838343493

MojoGrimoire.Comptime.typedHead 13050289096792468589

MojoGrimoire.Comptime.signatureOf 4554547154730904913

MojoGrimoire.Comptime.withDefaultLambdas 4571762726665988581

MojoGrimoire.Comptime.isUntyped 5437784834965337098

MojoGrimoire.Comptime.leavesTypes 15709595261360015364

MojoGrimoire.Comptime.usesName 1789370481317510220
```
