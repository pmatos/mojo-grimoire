import VersoManual
import MojoGrimoire.Comptime.Arguments
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Finding the values of parameters: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.bracketed?
*Definition: a single argument.* `f[3](x)` reads as a call of an element
until `f` is known to be a declaration with parameters.
:::

:::readable MojoGrimoire.Comptime.filledBy MojoGrimoire.Comptime.misfit MojoGrimoire.Comptime.noBrackets
*Definition: the arguments of the call.* Its arguments fill the parameters
by place or by name, as in any other call, before anything is inferred from
their types.
:::

:::readable MojoGrimoire.Comptime.libraryName
*Rule: brackets of a library method.* A constant in the brackets after a method
of the library stands for its value: with `comptime K = 2`, `v.slice[K]()` is
`v.slice[2]()`.
:::

:::readable MojoGrimoire.Comptime.paramTy MojoGrimoire.Comptime.boundsOf MojoGrimoire.Comptime.checkBounds MojoGrimoire.Comptime.argumentFor MojoGrimoire.Comptime.heldArgument?
*Rule: values of parameters.* A parameter whose `:` is followed by traits
takes a type that has each of them, and any other type is `typeMismatch`. So is
`None`, which is a value: its type is `NoneType`. A name in the brackets that
nothing declares is `unknownVariable`, also inside the type,
`Box[List[Nope]]`, whatever the traits are. A bound may be a constant that
names several traits. A parameter with a type takes
a value, which converts to that type as an argument of a call does. The type may
be `SIMDLength` or `DType`. The type of
a pointer or of a struct with an origin parameter, written in brackets, names its origin:
`f[Pointer[Int, origin_of(a)]]`. One that names none is `typeMismatch`, and so is the
type of a type, `f[type_of(Int)]`. For `f[n: IntLiteral]` the value must be a literal, and `n` is
one wherever it stands: after `f[300]`, `var x: Int8 = n` gives `44`.
:::

:::readable MojoGrimoire.Comptime.Start MojoGrimoire.Comptime.openFrom MojoGrimoire.Comptime.namesAround MojoGrimoire.Comptime.givenValues MojoGrimoire.Comptime.calledFor MojoGrimoire.Comptime.bindParams
*Rule: the parameters of a call.* What brackets have given before, as in
`comptime g = f[3, _]`, stays. Then each parameter takes the first of these
that there is: its argument in brackets, what inference finds, its default
value. A parameter that has none of them is `arityMismatch`, or `typeMismatch` when
the type of an argument names it: `3` is no `F[k]`. A parameter before `//`
may also come from the type of the value of a later one: `f[Float64(2.2)]()` gives
`dt` for `def f[dt: DType, //, v: Scalar[dt]]()`. A default value may
use the parameters before it. Then each claim after `where` must hold for these
values, or be proved from the claims that are known where the call stands. It may ask for
the type of an argument, `conforms_to(type_of(x), K)`. A
claim that does not hold is `violatedConstraint`.

A parameter `*ns: Int` or `*Ts: K` takes all the arguments in brackets that the
others leave, and there may be none. When the brackets give none, the arguments may: `f(S[1, 2]())`
gives `ns` both values for `def f[*ns: Int](x: S[*ns])`. In `g[*ns]` it takes what a parameter of that
kind stands for where the call is. This must then be all: `g[5, *ns]` is
`badUnpack`, and so is `*ns` for a single parameter.

A function type that bounds a parameter tells those that it names. For
`def f[U: Copyable, F: def(Int) -> U](g: F)`, a function that returns a `String` gives
`U` that type.
:::

```pins
MojoGrimoire.Comptime.libraryName 12153364278985541004

MojoGrimoire.Comptime.bracketed? 8595442382674473246

MojoGrimoire.Comptime.filledBy 5485096787225968947

MojoGrimoire.Comptime.misfit 15505489429590470649

MojoGrimoire.Comptime.paramTy 16957046044938500494

MojoGrimoire.Comptime.boundsOf 4054138674746791987

MojoGrimoire.Comptime.checkBounds 4315657985592516433

MojoGrimoire.Comptime.argumentFor 18138451317994190237

MojoGrimoire.Comptime.bindParams 11514743568718668162

MojoGrimoire.Comptime.heldArgument? 10950448494141213491

MojoGrimoire.Comptime.Start 13856510872568250594

MojoGrimoire.Comptime.openFrom 13948735882430886029

MojoGrimoire.Comptime.namesAround 5183501685315468305

MojoGrimoire.Comptime.givenValues 7027411098228591982

MojoGrimoire.Comptime.noBrackets 5651061183947958534

MojoGrimoire.Comptime.calledFor 13644121446074394017
```
