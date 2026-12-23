import VersoManual
import MojoGrimoire.Comptime.Arguments
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Finding the values of parameters: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.Found MojoGrimoire.Comptime.Found.add MojoGrimoire.Comptime.paramName MojoGrimoire.Comptime.State.sizeValue MojoGrimoire.Comptime.matchTy MojoGrimoire.Comptime.matchAll MojoGrimoire.Comptime.matchArg MojoGrimoire.Comptime.inferFrom
*Rule: inference.* What the brackets of a call leave open comes from the
types of its arguments: the declared type of each parameter is laid beside the
type of its argument, and a parameter `T` or `n` in brackets that stands alone
takes what is beside it. `Array[T, n]` beside `Array[Int, 3]` gives `T` and `n`.
Nothing is solved: `P[n + 1]` beside `P[4]` gives nothing for `n`. The first
argument that gives a parameter a value decides.
:::

:::readable MojoGrimoire.Comptime.bracketed?
*Definition: a single argument.* `f[3](x)` reads as a call of an element
until `f` is known to be a declaration with parameters.
:::

:::readable MojoGrimoire.Comptime.filledBy MojoGrimoire.Comptime.misfit
*Definition: the arguments of the call.* Its arguments fill the parameters
by place or by name, as in any other call, before anything is inferred from
their types.
:::

:::readable MojoGrimoire.Comptime.paramTy MojoGrimoire.Comptime.boundsOf MojoGrimoire.Comptime.checkBounds MojoGrimoire.Comptime.argumentFor
*Rule: values of parameters.* A parameter whose `:` is followed by traits
takes a type that has each of them, and any other type is `typeMismatch`. A
bound may be a constant that names several traits. A parameter with a type takes
a value, which converts to that type as an argument of a call does.
:::

:::readable MojoGrimoire.Comptime.bindParams
*Rule: the parameters of a call.* Each parameter takes the first of these
that there is: its argument in brackets, what inference finds, its default
value. A parameter that has none of them is `arityMismatch`. A default value may
use the parameters before it. Then each claim after `where` must hold for these
values, or be proved from the claims that are known where the call stands. A
claim that does not hold is `violatedConstraint`.
:::

```pins

MojoGrimoire.Comptime.Found 2909342043526485724

MojoGrimoire.Comptime.Found.add 409049471036152342

MojoGrimoire.Comptime.paramName 15007749612296127014

MojoGrimoire.Comptime.State.sizeValue 6676534160970212069

MojoGrimoire.Comptime.matchTy 5844878452934593430

MojoGrimoire.Comptime.matchAll 8364509710350805849

MojoGrimoire.Comptime.matchArg 17213339675150188240

MojoGrimoire.Comptime.inferFrom 16466452306180226167

MojoGrimoire.Comptime.bracketed? 10835328846888727133

MojoGrimoire.Comptime.filledBy 6432192375374070555

MojoGrimoire.Comptime.misfit 1167702868476817630

MojoGrimoire.Comptime.paramTy 10048046736198675445

MojoGrimoire.Comptime.boundsOf 11600650735414814656

MojoGrimoire.Comptime.checkBounds 471045042287303227

MojoGrimoire.Comptime.argumentFor 14863702329693248612

MojoGrimoire.Comptime.bindParams 10563107114054500697
```
