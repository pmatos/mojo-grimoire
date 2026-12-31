import VersoManual
import MojoGrimoire.Check.Generics
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Check.Generics` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Generic functions and their instances: readable blocks" =>

:::moduleDocs
:::

A generic function takes type parameters, each bound by traits, and a
call runs it at types that meet those bounds. A struct's method may take
type parameters too: it is then a generic method.

:::readable MojoGrimoire.Check.archetypesOf MojoGrimoire.Check.isInstance
*Definition: the archetype of a type parameter.* Each type parameter of a
generic function stands, in that function, for a type of its own. A function named as an instance of a generic
function of the program is one.
:::

:::readable MojoGrimoire.Check.decodeInstance MojoGrimoire.Check.splitTypeArgs
*Definition: the type arguments of an instance.* An instance is named by
its function and its type arguments, `g[S, Int]`, written in a call or
inferred. An argument can hold brackets and commas of its own, as in
`g[Tuple[S, Int]]`.
:::

:::readable MojoGrimoire.Check.boundNames MojoGrimoire.Check.conformsTo MojoGrimoire.Check.conformsTo.meets MojoGrimoire.Check.isArchetype MojoGrimoire.Check.givesBound
*Rule: a type that meets a bound.* The type of a type's name used as a value
(`typeValueName`) meets no bound. Every other type meets `AnyType`. A struct
meets the traits it names and those they inherit, transitively, and
`Copyable` or `ImplicitlyCopyable` when its values are copied so, and
`Movable` and `Deinitable` unless it opts out of them. A struct that is
`TrivialRegisterPassable` is also `RegisterPassable`, but not the other way
around, and one that is `Comparable` is also `Equatable`. A type that is
`Equatable`, `Hashable` and `Movable` meets `KeyElement`. The
archetype of a type parameter meets its bounds and what they inherit, and
`TrivialRegisterPassable` lets a value be moved, copied and destroyed.
Numbers, `Bool`, `String` and `Error` meet the prelude's traits that the section
on them gives, and no trait of the program. `NoneType` can be moved, copied, destroyed, written and
made without arguments. A list or an array is `Sized` and `Iterable`. A list is
`Movable`, an array is when its elements are, both are `Deinitable` when their
elements are, and either is `Copyable`, `Equatable`, `Writable` or `Hashable` when
its elements are. A list is also `Boolable` and `Defaultable`, whatever it holds,
and an array `Comparable` or `Defaultable` when its elements are. A trait that only an extension gives the
elements does not count for these. A vector is an `Indexer`.
The traits of
pointers and views are those of `refConforms`.
:::

:::readable MojoGrimoire.Check.lacksBound
*Definition: a bound that lacks a trait.* A type parameter lacks `Movable`
unless its bound gives `Movable`, `Copyable` or `ImplicitlyCopyable`, which
inherit it, and lacks `Deinitable` unless its bound gives `Deinitable`:
`ImplicitlyCopyable & Writable` may be copied and moved but not destroyed.
The type of `self` in a trait is as such a parameter whose bound is the trait. A
struct lacks what it opts out of. An array lacks what its elements lack, and a
list lacks `Deinitable` when they do.
:::

:::readable MojoGrimoire.Check.ownTraits
*Definition: library types that hold values.* An optional value, a tuple, a
dictionary and a set opt out of `Movable`, and of `Deinitable`, when a type they hold
lacks it.
:::

:::readable MojoGrimoire.Check.typeArgTy MojoGrimoire.Check.typeTextTy MojoGrimoire.Check.typeNameTy MojoGrimoire.Check.typeNameTy.preludeTy
*Definition: a type argument.* A type argument is a function type
(`functionKey`) or a type's name: a number
type's, `Bool`, `String`, `StaticString`, `Error`, `NoneType`, `Never`, or a struct's or
an archetype's; or it is `List[A]`, `Array[A, n]`, `Span[A]`, `Optional[A]`,
`Dict[B, A]` or `Tuple[A, B]` of type arguments $`A` and $`B`, or `StringSpan[_]`.
A view as an argument keeps no permission to change its elements. A literal, `None` or a trait
there is a value where a type is expected, `typeMismatch`, and a name of
nothing is `unknownVariable`.
:::

:::readable MojoGrimoire.Check.bindTypeArgs MojoGrimoire.Check.inferredCallee
*Rule: type arguments by keyword.* The type arguments that a call writes in
brackets, `f[U=Bool, T=Int](...)`, fill the type parameters as arguments fill
parameters. A type parameter left out takes its type from the arguments of the
call. A keyword that no type parameter takes is an error, `unexpectedKeyword`,
and comes after the errors of the binding of the call's arguments.
:::

:::readable MojoGrimoire.Check.instanceError MojoGrimoire.Check.instanceError.firstError
*Rule: an instance that cannot exist.* A call names an instance that cannot
exist when a type parameter is left unbound, or there are more type
arguments than parameters (`arityMismatch`); when a type argument is no
type (its error); or when it does not meet a bound of its parameter
(`typeMismatch`, or `typeAsValue` for the name of a generic type alone).
:::

:::readable MojoGrimoire.Check.Ty.substStructs MojoGrimoire.Check.FnParams.substStructs MojoGrimoire.Check.renameTypes
*Definition: archetypes replaced by types.* Replacing archetypes by types,
everywhere in a type, the elements of a tuple included, gives the types of
an instance.
:::

:::readable MojoGrimoire.Check.genericDecl MojoGrimoire.Check.genericParams MojoGrimoire.Check.genericMethod
*Definition: a generic method.* A generic method is named by its struct
and its name, `S.m`. Its type parameters are inferred from its arguments
after `self`, and a call `x.m(...)` on a value of the struct calls it. An `out`
parameter is the result of the function, and no argument fills it.
:::

:::readable MojoGrimoire.Check.genericCall MojoGrimoire.Check.bindTypes
*Rule: the instance a call runs.* A call of a generic function or method
with as many arguments as parameters binds each type parameter to the type
argument written for it, or else to a type that the arguments give. It
matches the type of each parameter with its argument's, in order, and the
first argument that has a type where the type parameter stands binds it. The
type parameter may be the whole type, the element of a list, an array, a view
or an optional value, the target of a pointer, one of the elements of a tuple, or a parameter or the
result of a function type, at any depth. The value `None` binds it to `NoneType`, but
meets no bound `Writable` or `Defaultable`, which `NoneType` in brackets does. A list, an array or a view given
for a view binds the type of its elements, and a value given for an optional
value binds what it holds. An integer literal is an `Int`, and a quoted one a `String` where
the type holds it, as `Optional[T]` does. A function binds its
function type.

When every type parameter is bound to a type that meets its bounds, the call
runs that instance, with its parameters and its result at those types. When
one is left unbound that no parameter's type holds, the call names an instance
that cannot exist (`arityMismatch`). Otherwise the call stays a call of the
generic function itself, whose arguments do not convert to their parameters'
archetypes: `typeMismatch`, as for an `Int` given for a `List[T]`, or
`arityMismatch` for too few or too many.
:::

```pins
MojoGrimoire.Check.archetypesOf 7234469441953373682

MojoGrimoire.Check.decodeInstance 3883752148705129132

MojoGrimoire.Check.boundNames 6625604062220603604

MojoGrimoire.Check.conformsTo 13287435182853364378

MojoGrimoire.Check.conformsTo.meets 15651207286979155444

MojoGrimoire.Check.isArchetype 17180173998674508891

MojoGrimoire.Check.typeArgTy 604684600341895657

MojoGrimoire.Check.instanceError 18229060815878782360

MojoGrimoire.Check.instanceError.firstError 6813906606316170295

MojoGrimoire.Check.Ty.substStructs 14695959076526647112

MojoGrimoire.Check.FnParams.substStructs 4024731155064711247

MojoGrimoire.Check.genericCall 15902219346775548841

MojoGrimoire.Check.isInstance 16177255312522433915

MojoGrimoire.Check.lacksBound 5210174960770790292

MojoGrimoire.Check.genericDecl 1651596830610867641

MojoGrimoire.Check.genericParams 14723326136630779964

MojoGrimoire.Check.genericMethod 6194633863241807213

MojoGrimoire.Check.splitTypeArgs 17976518644745967751

MojoGrimoire.Check.renameTypes 15993558287201896122

MojoGrimoire.Check.bindTypes 4955631513750987581

MojoGrimoire.Check.bindTypeArgs 5559176463316332328

MojoGrimoire.Check.inferredCallee 5989135812063670704

MojoGrimoire.Check.givesBound 14935082243281762407

MojoGrimoire.Check.ownTraits 3147627028983206089

MojoGrimoire.Check.typeTextTy 3982664231271805056

MojoGrimoire.Check.typeNameTy 7289674874261998335

MojoGrimoire.Check.typeNameTy.preludeTy 9933100512566937803
```
