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
that two functions' parameters of one name stay apart. A function named as an instance of a generic
function of the program is one.
:::

:::readable MojoGrimoire.Check.decodeInstance MojoGrimoire.Check.splitTypeArgs
*Definition: the type arguments of an instance.* An instance is named by
its function and its type arguments, `g[S, Int]`, written in a call or
inferred. An argument can hold brackets and commas of its own, as in
`g[Tuple[S, Int]]`.
:::

:::readable MojoGrimoire.Check.boundNames MojoGrimoire.Check.intTraits MojoGrimoire.Check.boolTraits MojoGrimoire.Check.stringTraits MojoGrimoire.Check.conformsTo MojoGrimoire.Check.isArchetype
*Rule: a type that meets a bound.* Every type meets `AnyType`. A struct
meets the traits it names and those they inherit, transitively, and
`Copyable` or `ImplicitlyCopyable` when its values are copied so, and
`Movable` and `Deinitable` always. The
archetype of a type parameter meets its bounds and what they inherit.
Numbers, `Bool` and `String` meet the prelude's traits they conform to: an
`Int8` is `Writable`, `Equatable` and `Comparable`, for example, and meets
no trait of the program. A list or an array is `Movable`, `Deinitable`, `Sized`
and `Iterable`, and it is `Copyable`, `Equatable`, `Writable` or `Hashable` when
its elements are.
:::

:::readable MojoGrimoire.Check.lacksBound
*Definition: a bound that lacks a trait.* A type parameter lacks `Movable`
unless its bound gives `Movable`, `Copyable` or `ImplicitlyCopyable`, which
inherit it, and lacks `Deinitable` unless its bound gives `Deinitable`:
`ImplicitlyCopyable & Writable` may be copied and moved but not destroyed.
A concrete type lacks neither.
:::

:::readable MojoGrimoire.Check.tyKey MojoGrimoire.Check.typeArgTy
*Definition: a type argument.* A type argument is a type's name: a number
type's, `Bool`, `String`, or a struct's or an archetype's. A literal or a trait
there is a value where a type is expected, `typeMismatch`, and a name of
nothing is `unknownVariable`.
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

:::readable MojoGrimoire.Check.genericCall MojoGrimoire.Check.bindTypes MojoGrimoire.Check.tupleTypes? MojoGrimoire.Check.heldTy?
*Rule: the instance a call runs.* A call of a generic function or method with as
many arguments as parameters binds each type parameter to the type of the
first argument whose parameter has that type, or holds it as the type of an
element of a tuple; an integer literal is an `Int`. When every one is bound to a type that meets its bounds, the call
runs that instance, with its parameters and its result at those types.
When one is left unbound, the call names an instance that cannot exist
(`arityMismatch`). Otherwise the call stays a call of the generic function
itself, whose arguments do not convert to their parameters' archetypes:
`typeMismatch`, or `arityMismatch` for too few or too many.
The type of what an optional value holds is read from its declaration in
the same way.
A view given for a parameter whose type is a view binds the type of its
elements.
:::

```pins
MojoGrimoire.Check.archetypeName 14738434327452392206

MojoGrimoire.Check.archetypesOf 12826379849024368574

MojoGrimoire.Check.decodeInstance 915461815183357207

MojoGrimoire.Check.boundNames 5524143952752980335

MojoGrimoire.Check.intTraits 8989548696180726851

MojoGrimoire.Check.boolTraits 8122422683684030169

MojoGrimoire.Check.stringTraits 9239723477084813259

MojoGrimoire.Check.conformsTo 8316525504218181561

MojoGrimoire.Check.isArchetype 5185527277748824065

MojoGrimoire.Check.tyKey 1577373182985425551

MojoGrimoire.Check.typeArgTy 239372594408932403

MojoGrimoire.Check.instanceError 867065534494376130

MojoGrimoire.Check.instanceError.firstError 2191248726185288358

MojoGrimoire.Check.Ty.substStructs 10461543440685445814

MojoGrimoire.Check.FnParams.substStructs 7540190150444524721

MojoGrimoire.Check.genericCall 12956638304108025289

MojoGrimoire.Check.isInstance 12077907807421223820

MojoGrimoire.Check.lacksBound 17625072972331337023

MojoGrimoire.Check.genericDecl 5939428714303864811

MojoGrimoire.Check.genericParams 17360456301879574961

MojoGrimoire.Check.genericMethod 1413533560762453150

MojoGrimoire.Check.splitTypeArgs 11233978245815415146

MojoGrimoire.Check.renameTypes 16910664029275753009

MojoGrimoire.Check.bindTypes 4272416772135004192

MojoGrimoire.Check.tupleTypes? 11738870378591472631

MojoGrimoire.Check.heldTy? 13112543002231364247
```
