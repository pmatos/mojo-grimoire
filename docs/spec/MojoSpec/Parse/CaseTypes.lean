import VersoManual
import MojoGrimoire.Parse.CaseTypes
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The members of an enum and a union" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.CaseShape MojoGrimoire.Parse.CaseShape.fields MojoGrimoire.Parse.caseShapes
*Definition: the shape of a case.* A case has a name, a number, and the types
of the values that it holds, in order.
:::

:::readable MojoGrimoire.Parse.heldAt MojoGrimoire.Parse.hasCase
*Definition: asking for a case.* A value has a case when its number is that of
the case. What the case holds then lies in the place that belongs to it.
:::

:::readable MojoGrimoire.Parse.makerDecl MojoGrimoire.Parse.noInitDecl
*Rule: making a value.* The static method of a case makes the value whose
number is that of the case and which holds its arguments, moved. A type with
cases has no other initializer, unless it declares one: `E()` is a
`noMatchingInit`. In a type with parameters all this belongs to each set of its
arguments: `B[Int].full(3)` makes a `B[Int]`.
:::

:::readable MojoGrimoire.Parse.hasRoom
*Rule: a larger alignment.* `@align(n)` may not leave room in a type with cases that
no case fills. That is so for an `enum` when $`n` is more than 1, and for a
`union` when it is more than the alignment of every value that its cases hold. A
running program is rejected with `violatedConstraint` where it makes a value of
such a `union`, or asks which case a value of such an `enum` has.
:::

:::readable MojoGrimoire.Parse.StructDecl.withCases MojoGrimoire.Parse.completeCases
*Rule: the traits of a type with cases.* An `enum` is `Movable`, `Copyable`,
`ImplicitlyCopyable`, `Equatable` and `Hashable` without saying so, and is used by
value. Its hash is that of the number of its case.
A `union` can be moved, and the rest only when it says so. Its copy copies
what its case holds, and its end ends that.
:::

```pins
MojoGrimoire.Parse.CaseShape 2467224291295614744

MojoGrimoire.Parse.CaseShape.fields 12434679724569016978

MojoGrimoire.Parse.caseShapes 16123419474083515648

MojoGrimoire.Parse.heldAt 11270483045419888668

MojoGrimoire.Parse.hasCase 9681893725855236758

MojoGrimoire.Parse.makerDecl 14848752201861150161

MojoGrimoire.Parse.noInitDecl 17214890477195201524

MojoGrimoire.Parse.StructDecl.withCases 11369204606942663021

MojoGrimoire.Parse.completeCases 15411792275737643545

MojoGrimoire.Parse.hasRoom 14831697936480557640
```
