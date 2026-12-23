import VersoManual
import MojoGrimoire.Check.PointerPlaces
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The origin of a place" =>

:::moduleDocs
:::

The type of a pointer names the place that it is made of. So the type of
`Pointer(to=x)` depends on the variables in scope, and that of a call on its
arguments.

:::readable MojoGrimoire.Check.Located MojoGrimoire.Check.OriginEnv MojoGrimoire.Check.Located.below MojoGrimoire.Check.Located.element MojoGrimoire.Check.Located.held MojoGrimoire.Check.isIterator MojoGrimoire.Check.Located.join
*Definition: a place and its parts.* A place has a type and an origin, and it
can change or not. A field, and an element of a list, add a step to the origin.
An element of an array has the origin of the array, and the target of a pointer
has the origin of the pointer. An element that a view shows has the origin of
the view. What an optional value holds is an element of it.
:::

:::readable MojoGrimoire.Check.placeAt MojoGrimoire.Check.exprAt MojoGrimoire.Check.exprTyAt MojoGrimoire.Check.elemTyAt
*Rule: the origin of an expression.* A variable is its own place, and a
reference stands for the places that it is bound to. A call that returns a
reference gives the places that the arguments named by its origin have. A
literal or another value that no variable holds is a place of its own, which a
pointer can only read. A literal of several pointers has elements of one type,
whose origin has the places of all.
:::

:::readable MojoGrimoire.Check.passedKind MojoGrimoire.Check.passedArgs MojoGrimoire.Check.referred MojoGrimoire.Check.Signature.settled
*Rule: what a call passes.* A parameter passed `mut`, and a `var` parameter,
can be changed through a pointer to it. A `read` parameter can only be read.
A pointer to a `ref` parameter can do what the caller can do. A value that the
call takes over is gone when the call ends.
:::

:::readable MojoGrimoire.Core.OriginPart.resolve MojoGrimoire.Check.resolveOrigins
*Rule: a written origin.* `origin_of(p, …)` is the set of the origins of the
places that it names. A reference in it stands for what it is bound to,
`q[]` for the target of the pointer `q`, and `q.origin` for the origin of `q`.
Unless the type says otherwise, the pointer can change its target when each of
these places can change.
:::

```pins
MojoGrimoire.Check.Located 0

MojoGrimoire.Check.OriginEnv 0

MojoGrimoire.Check.Located.below 0

MojoGrimoire.Check.Located.element 0

MojoGrimoire.Check.Located.held 0

MojoGrimoire.Check.isIterator 0

MojoGrimoire.Check.Located.join 0

MojoGrimoire.Check.placeAt 0

MojoGrimoire.Check.exprAt 0

MojoGrimoire.Check.exprTyAt 0

MojoGrimoire.Check.elemTyAt 0

MojoGrimoire.Check.passedKind 0

MojoGrimoire.Check.passedArgs 0

MojoGrimoire.Check.referred 0

MojoGrimoire.Check.Signature.settled 0

MojoGrimoire.Core.OriginPart.resolve 0

MojoGrimoire.Check.resolveOrigins 0
```
