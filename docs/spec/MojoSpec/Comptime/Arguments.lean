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
The type of the elements of a pointer or a view is laid beside that of the
argument's, and that of a list or an array, which converts to a view, too.
Nothing is solved: `P[n + 1]` beside `P[4]` gives nothing for `n`. The first
argument that gives a parameter a value decides.
:::

:::readable MojoGrimoire.Comptime.inferDefaults
*Rule: inference from default values.* A parameter in brackets that neither the
brackets nor the arguments of the call fix takes what the type of a default
value that the call uses tells: with `def f[X: Copyable](a: X = 5)`, the call
`f()` has `X` equal to `Int`, and `f("a")` has `String`. A default value that
names the parameter, such as `X()`, tells nothing of it.
:::

:::readable MojoGrimoire.Comptime.bracketed?
*Definition: a single argument.* `f[3](x)` reads as a call of an element
until `f` is known to be a declaration with parameters.
:::

:::readable MojoGrimoire.Comptime.typeOrTraits? MojoGrimoire.Comptime.literalText?
*Definition: types and texts.* An argument in brackets is a type or some traits
when it is written as one, or when it names a constant or a parameter that is
one. A string literal, or several joined with `+`, is a value of `StaticString`,
and no computed string is one.
:::

:::readable MojoGrimoire.Comptime.filledBy MojoGrimoire.Comptime.misfit
*Definition: the arguments of the call.* Its arguments fill the parameters
by place or by name, as in any other call, before anything is inferred from
their types.
:::

:::readable MojoGrimoire.Comptime.paramTy MojoGrimoire.Comptime.boundsOf MojoGrimoire.Comptime.checkBounds MojoGrimoire.Comptime.argumentFor MojoGrimoire.Comptime.heldArgument?
*Rule: values of parameters.* A parameter whose `:` is followed by traits
takes a type that has each of them, and any other type is `typeMismatch`. So is
`None`, which is a value: its type is `NoneType`. A name in the brackets that
nothing declares is `unknownVariable`, also inside the type,
`Box[List[Nope]]`, whatever the traits are. A bound may be a constant that
names several traits. A parameter with a type takes
a value, which converts to that type as an argument of a call does. The type of
a pointer or of a struct with an origin parameter, written in brackets, names its origin:
`f[Pointer[Int, origin_of(a)]]`. One that names none is `typeMismatch`.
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

MojoGrimoire.Comptime.Found.add 7975054571568858716

MojoGrimoire.Comptime.paramName 3362934714494985796

MojoGrimoire.Comptime.State.sizeValue 10861970484254347486

MojoGrimoire.Comptime.matchTy 17448525859429222534

MojoGrimoire.Comptime.matchAll 5624205009082076937

MojoGrimoire.Comptime.matchArg 11564582620652839639

MojoGrimoire.Comptime.inferFrom 5345165052309885421

MojoGrimoire.Comptime.bracketed? 15595283724232416787

MojoGrimoire.Comptime.filledBy 1093884363962649163

MojoGrimoire.Comptime.misfit 15505489429590470649

MojoGrimoire.Comptime.paramTy 1099369371294787228

MojoGrimoire.Comptime.boundsOf 4910175933938048065

MojoGrimoire.Comptime.checkBounds 13569318981809715174

MojoGrimoire.Comptime.argumentFor 14788155580432849222

MojoGrimoire.Comptime.bindParams 6365572809481419088

MojoGrimoire.Comptime.typeOrTraits? 15226024425554858219

MojoGrimoire.Comptime.literalText? 6004532326584160982

MojoGrimoire.Comptime.inferDefaults 4315915758876733906

MojoGrimoire.Comptime.heldArgument? 10950448494141213491
```
