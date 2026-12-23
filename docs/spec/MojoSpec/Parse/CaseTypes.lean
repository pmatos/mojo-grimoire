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
`noMatchingInit`.
:::

:::readable MojoGrimoire.Parse.caseEquality MojoGrimoire.Parse.caseInequality
*Rule: comparing values with cases.* Two values are equal when they have the
same case and what it holds is equal, compared from left to right until two
differ. Any `enum` can be compared, and a `union` when it says that it is
`Equatable`. A type that declares `__eq__` is compared by that.
:::

:::readable MojoGrimoire.Parse.caseWriter
*Rule: writing values with cases.* A type that says it is `Writable` and does
not declare `write_to` writes its name, a dot and the case. A `union` then
writes what the case holds between parentheses, with `, ` between two values,
as in `U.pair(1, 2)`, and the parentheses also when it holds nothing.
:::

:::readable MojoGrimoire.Parse.StructDecl.withCases MojoGrimoire.Parse.completeCases
*Rule: the traits of a type with cases.* An `enum` is `Movable`, `Copyable`,
`ImplicitlyCopyable` and `Equatable` without saying so, and is used by value.
A `union` can be moved, and the rest only when it says so. Its copy copies
what its case holds, and its end ends that.
:::

```pins

MojoGrimoire.Parse.CaseShape 2467224291295614744

MojoGrimoire.Parse.CaseShape.fields 12434679724569016978

MojoGrimoire.Parse.caseShapes 16123419474083515648

MojoGrimoire.Parse.heldAt 11270483045419888668

MojoGrimoire.Parse.hasCase 9681893725855236758

MojoGrimoire.Parse.makerDecl 14309275427001298711

MojoGrimoire.Parse.noInitDecl 17214890477195201524

MojoGrimoire.Parse.caseEquality 4780834222408187571

MojoGrimoire.Parse.caseInequality 5830360387427226282

MojoGrimoire.Parse.caseWriter 6882294009658040919

MojoGrimoire.Parse.StructDecl.withCases 3692292830314877315

MojoGrimoire.Parse.completeCases 13545522697270495417
```
