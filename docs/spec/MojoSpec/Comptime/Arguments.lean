import VersoManual
import MojoGrimoire.Comptime.Arguments
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Finding the values of parameters: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.Found MojoGrimoire.Comptime.Found.add MojoGrimoire.Comptime.Found.addToPack MojoGrimoire.Comptime.paramName MojoGrimoire.Comptime.mentions MojoGrimoire.Comptime.writtenArguments MojoGrimoire.Comptime.matchTy MojoGrimoire.Comptime.matchAll MojoGrimoire.Comptime.matchArg MojoGrimoire.Comptime.inferFrom
*Rule: inference.* What the brackets of a call leave open comes from the
types of its arguments: the declared type of each parameter is laid beside the
type of its argument, and a parameter `T` or `n` in brackets that stands alone
takes what is beside it. `Array[T, n]` beside `Array[Int, 3]` gives `T` and `n`,
and so do `StaticTuple[T, n]`, `IndexList[n]` and `BitSet[n]` beside one of these types.
Nothing is solved: `P[n + 1]` beside `P[4]` gives nothing for `n`. The first
argument that gives a parameter a value decides. For `*a: *Ts`, each argument
gives `*Ts` one more type.

`SIMD[DType.t, W]` beside a vector or a number gives `W` its number of lanes when
the lanes have the type `t` and `W` is declared with the type `SIMDLength`.
`Scalar[dt]` or `SIMD[dt, W]` beside a number or a vector gives `dt` the type of its
lanes: an `Int` gives `DType.int` and a literal such as `2.5` gives `DType.float64`. A
parameter of the type `Int` learns nothing there. A number of lanes that is still
open after its argument is a type mismatch, even when a later argument would
tell it.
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
*Definition: types and texts.* An argument in brackets is a type, a
vector type among them, or some traits when it is written as one, or when it names a constant or a parameter that is
one. A string literal, or several joined with `+`, is a value of `StaticString`,
and no computed string is one.
:::

:::readable MojoGrimoire.Comptime.filledBy MojoGrimoire.Comptime.misfit
*Definition: the arguments of the call.* Its arguments fill the parameters
by place or by name, as in any other call, before anything is inferred from
their types.
:::

:::readable MojoGrimoire.Comptime.libraryName
*Rule: brackets of a library method.* A constant in the brackets after a method
of the library stands for its value: with `comptime K = 2`, `v.slice[K]()` is
`v.slice[2]()`.
:::

:::readable MojoGrimoire.Comptime.paramTy MojoGrimoire.Comptime.boundsOf MojoGrimoire.Comptime.checkBounds MojoGrimoire.Comptime.argumentFor
*Rule: values of parameters.* A parameter whose `:` is followed by traits
takes a type that has each of them, and any other type is `typeMismatch`. So is
`None`, which is a value: its type is `NoneType`. A name in the brackets that
nothing declares is `unknownVariable`, also inside the type,
`Box[List[Nope]]`, whatever the traits are. A bound may be a constant that
names several traits. A parameter with a type takes
a value, which converts to that type as an argument of a call does. The type may
be `SIMDLength` or `DType`.
:::

:::readable MojoGrimoire.Comptime.bindParams
*Rule: the parameters of a call.* Each parameter takes the first of these
that there is: its argument in brackets, what inference finds, its default
value. A parameter that has none of them is `arityMismatch`. A default value may
use the parameters before it. Then each claim after `where` must hold for these
values, or be proved from the claims that are known where the call stands. A
claim that does not hold is `violatedConstraint`.

A parameter `*ns: Int` or `*Ts: K` takes all the arguments in brackets that the
others leave, and there may be none. In `g[*ns]` it takes what a parameter of that
kind stands for where the call is. This must then be all: `g[5, *ns]` is
`badUnpack`, and so is `*ns` for a single parameter.
:::

```pins
MojoGrimoire.Comptime.libraryName 12153364278985541004

MojoGrimoire.Comptime.literalText? 6004532326584160982

MojoGrimoire.Comptime.typeOrTraits? 9983379785819825495

MojoGrimoire.Comptime.Found 2552256058076135932

MojoGrimoire.Comptime.Found.add 7975054571568858716

MojoGrimoire.Comptime.paramName 3362934714494985796

MojoGrimoire.Comptime.matchTy 1174404732196016068

MojoGrimoire.Comptime.matchAll 5624205009082076937

MojoGrimoire.Comptime.matchArg 16628884705901815354

MojoGrimoire.Comptime.inferFrom 18291385788784767161

MojoGrimoire.Comptime.bracketed? 15595283724232416787

MojoGrimoire.Comptime.filledBy 10468265160238593189

MojoGrimoire.Comptime.misfit 15505489429590470649

MojoGrimoire.Comptime.paramTy 11225805325053522373

MojoGrimoire.Comptime.boundsOf 4054138674746791987

MojoGrimoire.Comptime.checkBounds 17897476031755624107

MojoGrimoire.Comptime.argumentFor 12871596043972022513

MojoGrimoire.Comptime.bindParams 15392762365989885125

MojoGrimoire.Comptime.mentions 11130917762983592811

MojoGrimoire.Comptime.inferDefaults 11133422294378746226

MojoGrimoire.Comptime.Found.addToPack 16196662054763140563

MojoGrimoire.Comptime.writtenArguments 7948343682011016938
```
