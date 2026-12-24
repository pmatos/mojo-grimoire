import VersoManual
import MojoGrimoire.Comptime.Arguments
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Finding the values of parameters: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.inferFrom
*Rule: arguments tell parameters.* The arguments of a call are taken in order, each
with the type of the parameter that it fills, and each tells what its type tells.
:::

:::readable MojoGrimoire.Comptime.matchConverted MojoGrimoire.Comptime.matchOrConvert
*Rule: conversion to an open type.* An argument whose own type tells nothing may
convert, when that determines all that is open: `3` to an `Optional`, `[1, 2]` to
a `SIMD[_, 2]`, a `Deque` or a `LinkedList`, `[4]` to a `Scalar`, and any value by an `@implicit` initializer of the struct.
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

:::readable MojoGrimoire.Comptime.typeOrTraits?
*Definition: types as arguments.* An argument in brackets is a type, a
vector type among them, or some traits when it is written as one, or when it
names a constant or a parameter that is one.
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
`f[Pointer[Int, origin_of(a)]]`. One that names none is `typeMismatch`.
:::

:::readable MojoGrimoire.Comptime.Start MojoGrimoire.Comptime.openFrom MojoGrimoire.Comptime.namesAround MojoGrimoire.Comptime.givenValues MojoGrimoire.Comptime.bindParams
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
:::

```pins
MojoGrimoire.Comptime.libraryName 12153364278985541004

MojoGrimoire.Comptime.typeOrTraits? 4438314561573377090

MojoGrimoire.Comptime.Found 2552256058076135932

MojoGrimoire.Comptime.Found.add 7975054571568858716

MojoGrimoire.Comptime.paramName 3362934714494985796

MojoGrimoire.Comptime.matchTy 12618814392356190372

MojoGrimoire.Comptime.matchAll 5624205009082076937

MojoGrimoire.Comptime.matchArg 16628884705901815354

MojoGrimoire.Comptime.inferFrom 5345165052309885421


MojoGrimoire.Comptime.bracketed? 8595442382674473246

MojoGrimoire.Comptime.filledBy 10468265160238593189

MojoGrimoire.Comptime.misfit 15505489429590470649

MojoGrimoire.Comptime.paramTy 11225805325053522373

MojoGrimoire.Comptime.boundsOf 4054138674746791987

MojoGrimoire.Comptime.checkBounds 4315657985592516433

MojoGrimoire.Comptime.argumentFor 4994438697353866034

MojoGrimoire.Comptime.argumentFor 13543548026390769616


MojoGrimoire.Comptime.bindParams 7608086899680764034

MojoGrimoire.Comptime.inferDefaults 9311882428155651342

MojoGrimoire.Comptime.matchConverted 18300958310086966932

MojoGrimoire.Comptime.writtenArguments 7948343682011016938

MojoGrimoire.Comptime.heldArgument? 10950448494141213491

MojoGrimoire.Comptime.matchOrConvert 9677277047574349666

MojoGrimoire.Comptime.Start 13856510872568250594

MojoGrimoire.Comptime.openFrom 13948735882430886029

MojoGrimoire.Comptime.namesAround 5183501685315468305

MojoGrimoire.Comptime.givenValues 13380245709478532508

```
