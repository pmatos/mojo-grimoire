import VersoManual
import MojoGrimoire.Check.HeldBounds
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Check.HeldBounds` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Methods that need a bound of what a type holds: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.heldTypes MojoGrimoire.Check.declaredParts
*Definition: the values in a value.* A value of a library type holds values of
the types in its brackets, and where one of these is a library type too, those
that it holds. What they are is known once each of these types is declared.
:::

:::readable MojoGrimoire.Check.lacksForMethod MojoGrimoire.Check.unprovenMethod MojoGrimoire.Check.placeOfParameter MojoGrimoire.Check.constraintError
*Rule: a constraint that is broken or not proved.* `v.copy()` needs values that can be
copied, and `v == w` and `v != w` values that can be compared, which for a dictionary or
a set must be copyable too. A method that may destroy an entry, such as `d[k] = w`, `|` or `pop`, needs keys and
values that are `Deinitable`. When a type that is no type parameter lacks this, the
call is a `violatedConstraint`, or a `notCopyable` where the type has no such method. When only type parameters lack
it, their bounds do not prove what the call needs, which is an `unprovenConstraint`. So in
`def f[T: Movable & Deinitable](v: Variant[Int, T])` the call `v.copy()` is unproven, and
with a type that cannot be copied in place of `Int` it is violated. The bounds of a type parameter `T` never say
enough for the methods of `MaybeUninit[T]` that need more of it, so these are unproven.
:::

:::readable MojoGrimoire.Check.operatorError
*Rule: comparing optional values.* `==` of two optional values has several declarations, so
where the held type cannot be compared none fits, `noMatchingMethod`. When only type parameters lack
equality, the comparison is an `unprovenConstraint`.
:::

```pins
MojoGrimoire.Check.heldTypes 9482857521671022808

MojoGrimoire.Check.declaredParts 13863544023163269247

MojoGrimoire.Check.lacksForMethod 11680684234430093476

MojoGrimoire.Check.unprovenMethod 11454035033620001177

MojoGrimoire.Check.constraintError 1613057739354056627

MojoGrimoire.Check.operatorError 8985394853959376100

MojoGrimoire.Check.placeOfParameter 3652422545734817333
```
