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

:::readable MojoGrimoire.Comptime.filledAt MojoGrimoire.Comptime.filledBy MojoGrimoire.Comptime.misfit MojoGrimoire.Comptime.noBrackets
*Definition: the arguments of the call.* Its arguments fill the parameters
by place or by name, as in any other call, before anything is inferred from
their types. Brackets after a function without parameters are
`unexpectedKeyword` when the first argument in them has a name, and else `arityMismatch`.
:::

:::readable MojoGrimoire.Comptime.libraryName
*Rule: brackets of a library method.* A constant in the brackets after a method
of the library stands for its value: with `comptime K = 2`, `v.slice[K]()` is
`v.slice[2]()`.
:::

:::readable MojoGrimoire.Comptime.checkBounds MojoGrimoire.Comptime.argumentFor MojoGrimoire.Comptime.heldArgument?
*Rule: values of parameters.* A parameter whose `:` is followed by traits
takes a type that has each of them, and any other type is `typeMismatch`. So is
`None`, which is a value: its type is `NoneType`. A trait is no type either, nor is a function type that is not `thin`. A name in the brackets that
nothing declares is `unknownVariable`, also inside the type,
`Box[List[Nope]]`, whatever the traits are. The type that an argument `None` gives is
neither `Writable` nor `Defaultable`, though `NoneType` in brackets is both. A trait that only a claim
gives a type counts where the claim holds, and in a branch that never runs a type parameter has each
trait. A parameter with a type takes
a value, which converts to that type as an argument of a call does. The type may
be `SIMDLength` or `DType`. The type of
a pointer or of a struct with an origin parameter, written in brackets, names its origin:
`f[Pointer[Int, origin_of(a)]]`. One that names none is `typeMismatch`, and so is the
type of a type, `f[type_of(Int)]`. For `f[n: IntLiteral]` the value must be a literal, and `n` is
one wherever it stands: after `f[300]`, `var x: Int8 = n` gives `44`.
A conditional in brackets expects nothing of its arms, so `f[.a if c else .b]` is
`caseWithoutType`.
:::

:::readable MojoGrimoire.Comptime.Start MojoGrimoire.Comptime.openFrom MojoGrimoire.Comptime.namesAround MojoGrimoire.Comptime.givenValues MojoGrimoire.Comptime.bindParams
*Rule: the parameters of a call.* What brackets have given before, as in
`comptime g = f[3, _]`, stays. Then each parameter takes the first of these
that there is: its argument in brackets, what inference finds, its default
value. A parameter that has none of them is `arityMismatch`, or `typeMismatch` when
the type of an argument names it: `3` is no `F[k]`. A parameter before `//`
may also come from the type of the value of a later one: `f[Float64(2.2)]()` gives
`dt` for `def f[dt: DType, //, v: Scalar[dt]]()`, and `f[g]()`, where `g` is a function, gives its
type for `T` in `def f[T: AnyType, //, h: T]()`. In a call of a function so may any parameter that the brackets
do not give: `f[_, 3]()` and `f[h=3]()` tell `T` in `def f[T: AnyType, h: T]()`. A list literal tells
the type of its elements: `f[[1.5, 2.0]]()` gives `Float64` for `T` in `def f[T: Copyable, //, xs: List[T]]()`. An argument of the call whose type is that of a function with a `ref`
parameter gives a type only to a parameter with a function type as its bound; for any other it is `arityMismatch`. Such a bound also refuses some functions whose type fits it (`boundConversionError?`).
A value may also come from the function
type that bounds a later parameter: with `[Q: AnyType, G: def(Int) raises Q -> Int](g: G)`
the function given for `g` tells `Q`, the type of its errors, which is `Never` for
one that does not raise. A default value may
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

MojoGrimoire.Comptime.filledBy 3540292728091839363

MojoGrimoire.Comptime.misfit 15505489429590470649

MojoGrimoire.Comptime.checkBounds 4404571755763769488

MojoGrimoire.Comptime.argumentFor 13574276936900316669

MojoGrimoire.Comptime.bindParams 17004154727280696439

MojoGrimoire.Comptime.heldArgument? 5380333569004312727

MojoGrimoire.Comptime.Start 13856510872568250594

MojoGrimoire.Comptime.openFrom 13948735882430886029

MojoGrimoire.Comptime.namesAround 5183501685315468305

MojoGrimoire.Comptime.givenValues 13278129675741636010

MojoGrimoire.Comptime.noBrackets 16671860234782589311

MojoGrimoire.Comptime.filledAt 17828967540209415453
```
