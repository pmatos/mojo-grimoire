import VersoManual
import MojoGrimoire.Comptime.LambdaArguments
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Functions without a name as arguments: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.LambdaCallee MojoGrimoire.Comptime.withLambdas MojoGrimoire.Comptime.calleesOf MojoGrimoire.Comptime.familyCallees MojoGrimoire.Comptime.methodsOf MojoGrimoire.Comptime.typeCallees MojoGrimoire.Comptime.openCallees MojoGrimoire.Comptime.receiverType? MojoGrimoire.Comptime.openBound?
*Rule: a `lambda` as an argument.* It takes the types that it leaves out from the parameter of
the declaration that the call runs. Where several may run, the first one that the call fits gives them. A function with parameters in brackets is
an argument where a function type with brackets bounds the type of the parameter. A `lambda` given for one writes as many parameters in brackets as
the type does, or it is `typeMismatch`: `def(Some[K])` writes none. A `lambda` without
types that fits no initializer of a struct is `noMatchingInit`.
:::

:::readable MojoGrimoire.Comptime.toldBy MojoGrimoire.Comptime.expectedLambda
*Rule: what the call tells first.* The type of the parameter may name parameters in brackets, as in
`def m[T: Copyable, F: def(T) -> T](x: T, f: F)`. The brackets of the call and its other arguments give these. A `lambda` takes no type that names one that nothing tells.
:::

:::readable MojoGrimoire.Comptime.behindName
*Rule: a name for the function type.* A `comptime` name of a function type, as the type of the parameter or as its only bound, gives
a `lambda` no types: one that leaves out a type is `typeMismatch` there, and `noMatchingInit` for an initializer.
:::

```pins
MojoGrimoire.Comptime.LambdaCallee 13427912119416321599

MojoGrimoire.Comptime.withLambdas 3958047948654656059

MojoGrimoire.Comptime.calleesOf 4640516600052240885

MojoGrimoire.Comptime.familyCallees 9735989061935863579

MojoGrimoire.Comptime.methodsOf 9964644053478164836

MojoGrimoire.Comptime.typeCallees 14987668841689679266

MojoGrimoire.Comptime.openCallees 3824621901410594607

MojoGrimoire.Comptime.receiverType? 5133080754433910123

MojoGrimoire.Comptime.openBound? 9541348052446652852

MojoGrimoire.Comptime.toldBy 5252826062120771963

MojoGrimoire.Comptime.expectedLambda 7756634016799727902

MojoGrimoire.Comptime.behindName 1429515041498752300
```
