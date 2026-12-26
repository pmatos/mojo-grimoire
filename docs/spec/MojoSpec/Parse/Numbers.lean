import VersoManual
import MojoGrimoire.Parse.Numbers
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The types of number literals" =>

:::moduleDocs
:::

A literal of a number has an exact value and no type of its own until
something expects one.

:::readable MojoGrimoire.Parse.literalNumber? MojoGrimoire.Parse.literalTruth? (pin := MojoGrimoire.Core.FloatNumber.toBool)
*Definition: the value of a literal.* The value of an integer literal is an
integer, and that of a floating-point literal a rational number, an
infinity or a NaN. As a condition, a literal is true unless its value is
zero.
:::

:::readable MojoGrimoire.Parse.given MojoGrimoire.Parse.laneGiven MojoGrimoire.Parse.viewable MojoGrimoire.Core.Param.keepsPlace MojoGrimoire.Parse.wholeSlice MojoGrimoire.Parse.wholeView MojoGrimoire.Parse.takenAsList MojoGrimoire.Parse.notViewed MojoGrimoire.Parse.readingView (pin := MojoGrimoire.Core.Number.ofInt)
*Rule: a literal where a type is expected.* Where a number type is expected,
an integer literal becomes a number of that type, its value wrapped to an
integer type and rounded to a floating-point one. A floating-point literal
takes a floating-point type in the same way. Where an integer type or a
boolean scalar is expected, even `2.0` is `violatedConstraint`. Where a
boolean scalar is expected, a $`\mathsf{Bool}` converts to one. Where a vector
is expected, a number may fill its lanes (`filled?`). Nothing else
converts by being expected.
A list, an array or a view that a place holds, or that a call or a copy gives,
converts to a view where a view is expected, and shows all of its elements,
as the slice `a[:]` does. So does the new list of `List[T]()` or of `a.copy()`,
which dies after the call, but not to a view that changes its elements. A transfer `a^` there is a place that the view borrows. The literal `[]` has no type to
convert from. A view converts
to a list of copies of its elements where a list is expected. `Span(a)`
of a view $`a` only reads the elements. A parameter
taken `mut` or `ref` accepts no converted argument (`keepsPlace`).
:::

:::readable MojoGrimoire.Parse.heldView MojoGrimoire.Parse.seenBy? MojoGrimoire.Parse.shownView MojoGrimoire.Parse.shownViews
*Rule: views that name their origin.* Where a field or a parameter of the type
`Span[T, Self.o]` is expected, a view of elements of type $`T` is taken as one
with that origin. Every read of such a field gives a plain view. A view of any origin
stays one where such a view is expected. The same holds for the elements of a list
of views, and for the list as a whole.
:::

:::readable MojoGrimoire.Parse.balanced MojoGrimoire.Parse.float64 (pin := MojoGrimoire.Parse.given)
*Rule: a literal beside a number.* A literal operand takes the type of the
other operand, on either side of the operator, but for a power.
A $`\mathsf{Bool}` beside a boolean scalar converts to one, except under
`and` and `or`. A list or an array beside a view stays what it is, except under `==`
and `!=`.

Two literals keep their exact values, and an integer literal counts as a
floating-point one beside one. But an integer literal on the left of a
comparison, `//` or `%` with a floating-point literal on the right is
`violatedConstraint`, so `1.5 > 1` is true and `1 < 1.5` is rejected. The
operators on bits take no floating-point literal.
:::

:::readable MojoGrimoire.Parse.powerOperands
*Rule: the operands of a power.* In a power of an integer base neither
operand takes the other's type: an integer literal as base or exponent is an
$`\mathsf{Int}`. A floating-point literal is a `Float64` as the base, and as
the exponent takes the type of a floating-point base.
:::

:::readable MojoGrimoire.Parse.mergedElems
*Rule: the elements of a literal.* In a list literal with no
expected type, the literals of numbers take the type of the first element
that is a number with a type. So `[1, Int8(2), 3]` has elements of type `Int8`.
A vector among the elements gives them all its type.
:::

:::readable MojoGrimoire.Parse.foldIntegers MojoGrimoire.Parse.foldBinary MojoGrimoire.Parse.foldUnary (pin := MojoGrimoire.Core.IntOp.evalLiteral) (pin := MojoGrimoire.Core.FloatOp.evalLiteral) (pin := MojoGrimoire.Core.FloatCmp.eval)
*Rule: operations on literals.* An operation on integer literals gives the
literal of its exact value (0 for a shift by a negative count), and so does one with
a floating-point literal:
`0.1 + 0.2` is exactly $`3/10`. A power of a floating-point literal is that
of `Float64`s. A comparison of two literals gives a
$`\mathsf{Bool}`, also when they are too large for $`\mathsf{Int}`.
A `-` before a literal keeps it one, and a `+` before a floating-point one
gives a `Float64`. The signs and `~` keep the type of a number, `~` keeps $`\mathsf{Bool}`, and
a conversion has the type that it names.
:::

:::readable MojoGrimoire.Parse.intIndex
*Rule: indices.* An index into a list, an array or a range may be of any
integer type, and converts to $`\mathsf{Int}`. That of a number, `x[i]`, is not
converted: a number of another type than $`\mathsf{Int}` is `typeMismatch` there.
:::

:::readable MojoGrimoire.Parse.numberCallee? MojoGrimoire.Parse.numberBound MojoGrimoire.Parse.literalConstant (pin := MojoGrimoire.Core.IntKind.bounds) (pin := MojoGrimoire.Core.FloatFormat.maxFinite)
*Definition: number types as names.* A name denotes a number type where the
program has not taken the name for a struct or a function. `T.MIN` and
`T.MAX`, also spelled `T.min` and `T.max`, are the least and the greatest
value of the type. Those of a floating-point type are its infinities, and
a format without infinities has none (`violatedConstraint`).
`T.MIN_FINITE` and `T.MAX_FINITE`, also in lower case, are the least and
the greatest finite value. The special formats have no bounds.
`FloatLiteral` has the constants `infinity`, `negative_infinity`, `nan` and `negative_zero`.
A literal has them too, `(1.5).infinity`, and like it they become any floating-point type.
:::

```pins
MojoGrimoire.Parse.given 6961402001418603526

MojoGrimoire.Core.Number.ofInt 17370661741731741587

MojoGrimoire.Parse.balanced 10860134965540415882

MojoGrimoire.Parse.mergedElems 15036537233163404842

MojoGrimoire.Parse.foldBinary 1945846629470405704

MojoGrimoire.Parse.foldUnary 9803134708561784031

MojoGrimoire.Core.IntOp.evalLiteral 7366511904533364640

MojoGrimoire.Parse.intIndex 17297394490627193765

MojoGrimoire.Parse.numberCallee? 2096736350361706900

MojoGrimoire.Parse.numberBound 2317873488837550321

MojoGrimoire.Core.IntKind.bounds 14769557542867983223

MojoGrimoire.Parse.literalNumber? 11291291764462331427

MojoGrimoire.Parse.literalTruth? 8245221070388253719

MojoGrimoire.Core.FloatNumber.toBool 13169503225850844850

MojoGrimoire.Parse.float64 16545909385476394634

MojoGrimoire.Parse.powerOperands 14069520154839847929

MojoGrimoire.Parse.foldIntegers 7116090634915931424

MojoGrimoire.Core.FloatOp.evalLiteral 7360747101960458692

MojoGrimoire.Core.FloatCmp.eval 15273233520112403010

MojoGrimoire.Core.FloatFormat.maxFinite 9759899685804441055

MojoGrimoire.Parse.viewable 14104252344805578396

MojoGrimoire.Core.Param.keepsPlace 15962961826977909443

MojoGrimoire.Parse.wholeSlice 2135124133628709844

MojoGrimoire.Parse.wholeView 14295159821576206155

MojoGrimoire.Parse.takenAsList 4326356162506300392

MojoGrimoire.Parse.readingView 14683855632774569090

MojoGrimoire.Parse.laneGiven 4109783016742841306

MojoGrimoire.Parse.heldView 11604131663875358933

MojoGrimoire.Parse.shownView 9590438256713581447

MojoGrimoire.Parse.shownViews 8517918238215732497

MojoGrimoire.Parse.literalConstant 5106155604246816264

MojoGrimoire.Parse.notViewed 10813893157069403303

MojoGrimoire.Parse.seenBy? 5129787828028462511
```
