import VersoManual
import MojoGrimoire.Parse.BareTypes
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Types written without parameters" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.openedName MojoGrimoire.Parse.isBareType MojoGrimoire.Parse.standsFor MojoGrimoire.Parse.bareDecl
*Rule: a declaration with a bare type.* `var xs: List = e` is `var xs: T = e`
with the type $`T` that $`e` has alone. `List`, `Array`, `SIMD`, `Scalar`, `Tuple`, `Span` and
`Variant` can stand so, also as `List[_]` and `List[...]`, and so can `Atomic` in a file that imports it. A list literal
gives a `List` of the type that its first element has, and the others convert to
that type. An empty literal gives no type and one whose elements do not convert gives
none that fits, which is $`\mathsf{noMatchingInit}`. So is a literal for a type of
another kind. A value of another kind is a
$`\mathsf{typeMismatch}`. A list or an array gives a `Span` a view of all its elements.
A value that is no variant gives a `Variant` no types, which is a `violatedConstraint`.
:::

:::readable MojoGrimoire.Parse.joinsFirst MojoGrimoire.Parse.bareComprehension
*Rule: elements that come later.* A number literal converts to any number type
that the first element has, so `[1.5, 2]` is a `List[Float64]`, and `[1, 2.5]` fits none. The
elements of a comprehension come too late to give the type its parameter:
`var xs: List = [i for i in r]` is a $`\mathsf{typeMismatch}`. For a type that
cannot be filled so, such as `Array`, it is $`\mathsf{missingMethod}`.
:::

:::readable MojoGrimoire.Parse.typedRef MojoGrimoire.Parse.standsAlone MojoGrimoire.Parse.misfitRef MojoGrimoire.Parse.convertedRef
*Rule: a `ref` with a type.* In `ref x: T = e` the type $`T` must be the type
of $`e`, or its name without parameters. Otherwise $`e` is converted to $`T`, and `x`
names the new value, which lives until the last use of `x`. A type whose values are passed in
registers, such as `Int`, gives no place to name: `ref x: Int = 1` is
`escapingReference`. A value that does not convert is $`\mathsf{typeMismatch}`.
:::

```pins
MojoGrimoire.Parse.standsFor 11255199273867898555

MojoGrimoire.Parse.bareDecl 10485913577270575109

MojoGrimoire.Parse.typedRef 15316676408260274471

MojoGrimoire.Parse.standsAlone 2859180272636155744

MojoGrimoire.Parse.misfitRef 148950396881336115

MojoGrimoire.Parse.openedName 13299767109483281654

MojoGrimoire.Parse.isBareType 8876594510227526221

MojoGrimoire.Parse.joinsFirst 11435420591823237155

MojoGrimoire.Parse.bareComprehension 4464324660610298318

MojoGrimoire.Parse.convertedRef 13653646008900148215
```
