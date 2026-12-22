import VersoManual
import MojoGrimoire.Parse.Numbers
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The types of integer literals" =>

:::moduleDocs
:::

An integer literal has an exact value and no type of its own until something
expects one.

:::readable MojoGrimoire.Parse.given (pin := MojoGrimoire.Core.Number.ofInt)
*Rule: a literal where a type is expected.* Where a number type is expected,
an integer literal becomes a number of that type, its value wrapped. Where a
boolean scalar is expected, a $`\mathsf{Bool}` converts to one. Nothing else
converts by being expected.
:::

:::readable MojoGrimoire.Parse.balanced
*Rule: a literal beside a number.* A literal operand takes the type of the
other operand, on either side of the operator. In a power neither operand
takes the other's type: a literal base or exponent is an $`\mathsf{Int}`.
A $`\mathsf{Bool}` beside a boolean scalar converts to one, except under
`and` and `or`.
:::

:::readable MojoGrimoire.Parse.mergedElems
*Rule: the elements of a literal.* In a list literal with no
expected type, the integer literals take the type of the first element that
is a number with a type. So `[1, Int8(2), 3]` has elements of type `Int8`.
:::

:::readable MojoGrimoire.Parse.foldBinary MojoGrimoire.Parse.foldUnary (pin := MojoGrimoire.Core.IntOp.evalLiteral)
*Rule: operations on literals.* An operation on integer literals gives the
literal of its exact value. A comparison of two literals gives a
$`\mathsf{Bool}`, also when they are too large for $`\mathsf{Int}`.
The signs and `~` keep the type of a number, `~` keeps $`\mathsf{Bool}`, and
a conversion has the type that it names.
:::

:::readable MojoGrimoire.Parse.intIndex
*Rule: indices.* An index into a list, an array or a number may be of any
integer type, and converts to $`\mathsf{Int}`.
:::

:::readable MojoGrimoire.Parse.numberCallee? MojoGrimoire.Parse.numberBound (pin := MojoGrimoire.Core.IntKind.bounds)
*Definition: number types as names.* A name denotes a number type where the
program has not taken the name for a struct or a function. `T.MIN` and
`T.MAX`, also spelled `T.min` and `T.max`, are the least and the greatest
value of the type.
:::

```pins
MojoGrimoire.Parse.given 7575991211783494108

MojoGrimoire.Core.Number.ofInt 6157384724372863235

MojoGrimoire.Parse.balanced 11797861772217964589

MojoGrimoire.Parse.mergedElems 14553759942466304164

MojoGrimoire.Parse.foldBinary 10749121549763312932

MojoGrimoire.Parse.foldUnary 6386733884738220857

MojoGrimoire.Core.IntOp.evalLiteral 717562784648535468

MojoGrimoire.Parse.intIndex 6914047422694891815

MojoGrimoire.Parse.numberCallee? 1582441762930283827

MojoGrimoire.Parse.numberBound 5637607138212448892

MojoGrimoire.Core.IntKind.bounds 17871543328869035876
```
