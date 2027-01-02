import VersoManual
import MojoGrimoire.Parse.NumberOfList
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Numbers from list literals" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.valueOfList MojoGrimoire.Parse.onlyValue
*Rule: a number from a list literal.* For a number type or $`\mathsf{Bool}` $`T`, the
call `T(e)` of a list literal $`e` converts the one value in $`e`, which may lie in
literals inside it: `Int([[3]])` is `Int(3)`. Each value in $`e` is a literal of a
number, a $`\mathsf{Bool}` or, for a number type, a number of any type: `Float32([x])` converts a
`Float64` $`x`, and `Float32([True])` is 1. With any
other value among them, or with a literal that has no element or several, the call is
`noMatchingInit`. When all the values are of these kinds, one is a floating-point literal and
$`T` is no floating-point type, it is `violatedConstraint`, however many values there are.
:::

:::readable MojoGrimoire.Parse.lateMisfit
*Rule: when such a call fails.* A wrong number of values and a floating-point literal
are errors of the instantiated call. So `False and Bool([1, 2])` is valid, since its
right operand is never instantiated. A value of another type is an error there too.
:::

:::readable MojoGrimoire.Parse.fraction?
*Rule: a floating-point literal in brackets for an integer.* Where an integer type is expected,
`[1.5]` is `violatedConstraint` at instantiation, as for a vector of integers.
:::

:::readable MojoGrimoire.Parse.floatsForBool
*Rule: floating-point literals where a truth value is expected.* A list literal of
literals of numbers does not convert to a $`\mathsf{Bool}`. Where one is expected, it
is `noMatchingInit`, while a list literal of any other values, but for $`\mathsf{Bool}`s
alone, is `typeMismatch`. This rule is for literals with a floating-point literal in them.
:::

```pins
MojoGrimoire.Parse.valueOfList 7266211384607970909

MojoGrimoire.Parse.onlyValue 17655080541997733167

MojoGrimoire.Parse.floatsForBool 11418775780971798361

MojoGrimoire.Parse.lateMisfit 15531289793489474821

MojoGrimoire.Parse.fraction? 15885165374148698496
```
