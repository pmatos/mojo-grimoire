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

:::readable MojoGrimoire.Check.archetypeName MojoGrimoire.Check.archetypesOf MojoGrimoire.Check.isInstance
*Definition: the archetype of a type parameter.* Each type parameter of a
generic function stands, in that function, for a type of its own, named
after the parameter and the function, or the struct and the method, so
that two functions' parameters of one name stay apart, as do those of the copies of
a function with `*xs`. A function named as an instance of a generic
function of the program is one.
:::

:::readable MojoGrimoire.Check.decodeInstance MojoGrimoire.Check.splitTypeArgs
*Definition: the type arguments of an instance.* An instance is named by
its function and its type arguments, `g[S, Int]`, written in a call or
inferred. An argument can hold brackets and commas of its own, as in
`g[Tuple[S, Int]]`.
:::

:::readable MojoGrimoire.Check.boundNames MojoGrimoire.Check.intTraits MojoGrimoire.Check.boolTraits MojoGrimoire.Check.stringTraits MojoGrimoire.Check.errorTraits MojoGrimoire.Check.staticStringTraits MojoGrimoire.Check.conformsTo MojoGrimoire.Check.isArchetype
*Rule: a type that meets a bound.* Every type meets `AnyType`. A struct
meets the traits it names and those they inherit, transitively, and
`Copyable` or `ImplicitlyCopyable` when its values are copied so, and
`Movable` and `Deinitable` unless it is marked as not so. A struct that is
`TrivialRegisterPassable` is also `RegisterPassable`, but not the other way
around. The
archetype of a type parameter meets its bounds and what they inherit.
Numbers, `Bool` and `String` meet the prelude's traits they conform to: an
`Int8` is `Writable`, `Equatable`, `Comparable` and `Sized`, for example, and meets
no trait of the program. `NoneType` can be moved, copied, destroyed, written and
made without arguments. A list or an array is `Movable`, `Deinitable`, `Sized`
and `Iterable`, and it is `Copyable`, `Equatable`, `Writable` or `Hashable` when
its elements are. A `String` is not `Sized`. A pointer can be copied implicitly, moved,
destroyed, passed in registers, written, compared for equality and order, and made an
integer, whatever it points to; it is not `Hashable`, `Boolable` or `Defaultable`. A view
can be copied implicitly, moved, destroyed and passed in registers, and is `Boolable` and
`Defaultable`. A `Span` is `Sized` and `Iterable` too, and `Writable`, `Equatable` or
`Hashable` when its elements are. A `StringSpan` is `Writable`, `Equatable` and
`Hashable`, but not `Sized` or `Iterable`.
:::

:::readable MojoGrimoire.Check.lacksBound MojoGrimoire.Check.lacksWithin
*Definition: a bound that lacks a trait.* A type parameter lacks `Movable`
unless its bound gives `Movable`, `Copyable` or `ImplicitlyCopyable`, which
inherit it, and lacks `Deinitable` unless its bound gives `Deinitable`:
`ImplicitlyCopyable & Writable` may be copied and moved but not destroyed.
A list, an array, a tuple or an optional value lacks `Deinitable` when what it
holds does. A concrete type lacks neither, except memory that must be given away
(`givenAway`), which lacks `Deinitable`.
:::

:::readable MojoGrimoire.Check.tyKey MojoGrimoire.Check.typeArgTy MojoGrimoire.Check.typeTextTy MojoGrimoire.Check.typeNameTy
*Definition: a type argument.* A type argument is a type's name: a number
type's, `Bool`, `String`, or a struct's or an archetype's; or it is
`List[A]` or `Array[A, n]` of a type argument $`A`. A literal or a trait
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
(`typeMismatch`).
:::

:::readable MojoGrimoire.Check.Ty.substStructs MojoGrimoire.Check.FnParams.substStructs MojoGrimoire.Check.renameTypes
*Definition: archetypes replaced by types.* Replacing archetypes by types,
everywhere in a type, the elements of a tuple included, gives the types of
an instance.
:::

:::readable MojoGrimoire.Check.genericDecl MojoGrimoire.Check.genericParams MojoGrimoire.Check.genericMethod
*Definition: a generic method.* A generic method is named by its struct
and its name, `S.m`. Its type parameters are inferred from its arguments
after `self`, and a call `x.m(...)` on a value of the struct calls it.
:::

:::readable MojoGrimoire.Check.variantTypes?
*Definition: the types of a variant.* They are read from the declaration of its
type, which has a hidden list for each.
:::

:::readable MojoGrimoire.Check.genericCall MojoGrimoire.Check.bindTypes MojoGrimoire.Check.tupleTypes? MojoGrimoire.Check.heldTy?
*Rule: the instance a call runs.* A call of a generic function or method
with as many arguments as parameters binds each type parameter to the type
argument written for it, or else to a type that the arguments give. It
matches the type of each parameter with its argument's, in order, and the
first argument that has a type where the type parameter stands binds it. The
type parameter may be the whole type, the element of a list, an array, a view
or an optional value, one of the elements of a tuple, or a parameter or the
result of a function type, at any depth. A list, an array or a view given
for a view binds the type of its elements, and a value given for an optional
value binds what it holds. An integer literal is an `Int`.

When every type parameter is bound to a type that meets its bounds, the call
runs that instance, with its parameters and its result at those types. When
one is left unbound that no parameter's type holds, the call names an instance
that cannot exist (`arityMismatch`). Otherwise the call stays a call of the
generic function itself, whose arguments do not convert to their parameters'
archetypes: `typeMismatch`, as for an `Int` given for a `List[T]`, or
`arityMismatch` for too few or too many.
The type of what an optional value holds is read from its declaration, and so
are the types of a variant, of a dictionary or of another type of the library.
:::

```pins
MojoGrimoire.Check.archetypeName 625419714501270164

MojoGrimoire.Check.archetypesOf 7234469441953373682

MojoGrimoire.Check.decodeInstance 3883752148705129132

MojoGrimoire.Check.boundNames 2376638610322132711

MojoGrimoire.Check.intTraits 13516554495937027151

MojoGrimoire.Check.boolTraits 9705158589051177863

MojoGrimoire.Check.stringTraits 2448157315219330688

MojoGrimoire.Check.conformsTo 2330002980412611628


MojoGrimoire.Check.isArchetype 17180173998674508891

MojoGrimoire.Check.tyKey 7031344349770645019

MojoGrimoire.Check.typeArgTy 604684600341895657

MojoGrimoire.Check.instanceError 4875773830584275619

MojoGrimoire.Check.instanceError.firstError 11509213981556567621

MojoGrimoire.Check.Ty.substStructs 14695959076526647112

MojoGrimoire.Check.FnParams.substStructs 13063062278097368673

MojoGrimoire.Check.genericCall 13973383825184755516

MojoGrimoire.Check.isInstance 16177255312522433915

MojoGrimoire.Check.lacksBound 14884288039851617120

MojoGrimoire.Check.genericDecl 1651596830610867641

MojoGrimoire.Check.genericParams 2551784713939311589

MojoGrimoire.Check.genericMethod 6194633863241807213

MojoGrimoire.Check.splitTypeArgs 17976518644745967751

MojoGrimoire.Check.renameTypes 15993558287201896122

MojoGrimoire.Check.bindTypes 11569634489069244170

MojoGrimoire.Check.tupleTypes? 3105195587257595286

MojoGrimoire.Check.heldTy? 17553294136030221065

MojoGrimoire.Check.bindTypeArgs 5559176463316332328

MojoGrimoire.Check.inferredCallee 5989135812063670704

MojoGrimoire.Check.lacksWithin 2036882384181940522

MojoGrimoire.Check.variantTypes? 6001181936901989265

MojoGrimoire.Check.typeTextTy 14800537991817139521

MojoGrimoire.Check.typeNameTy 342476938732280691

MojoGrimoire.Check.errorTraits 18312651608359429847

MojoGrimoire.Check.staticStringTraits 15819012429600606402
```
