import VersoManual
import MojoGrimoire.Parse.Binary
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Choosing a binary operation" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.TyEnv.binary (pin := MojoGrimoire.Parse.chooseBinary) (pin := MojoGrimoire.Check.testedSame) (pin := MojoGrimoire.Parse.stringCall) (pin := MojoGrimoire.Parse.TyEnv.heldCopy) (pin := MojoGrimoire.Parse.converts) (pin := MojoGrimoire.Parse.TyEnv.compared) (pin := MojoGrimoire.Parse.borrowedOperand)
First infer the operands independently. When `and` or `or` returns
one of two operands of the same type, it keeps that type, where a quoted
literal counts as a `String`. Otherwise
each operand is tested for truth and the result is a `Bool`.

For other operators, consider methods of the left operand and reflected
methods of the right operand, where a quoted literal fits a `String`
parameter. A list literal may acquire its expected
type from either candidate. Check whether each argument can be passed
by the required convention. A selected call evaluates both operands
from left to right, including when its receiver is the second operand.
Comparisons borrow transfers when the method borrows them.

If no declared method applies, addition, repetition with `*` and
comparisons on a String or a quoted literal use that receiver and borrow
both operands. The sum of two quoted literals is the literal of their
joined text, and so is its type. An open list literal on the right of
`*` repeats the text as an `Int`. An integer operand
can require a literal on the other side to supply an `Int`. A literal of
one `Int` on the left stays a literal, as Mojo builds it once a getter
on the right has been called.

For comparisons of arrays and lists, a literal on the right can take
the type of the left operand. One on the left can take the type of
the right operand when the corresponding comparison is available.
A literal with a type of its own, such as `List[u]()`, supplies
that type too. A conversion requires a fit, except on the right of
a list equality or inequality, where an undecided fit leaves the
list type as the expectation for `__eq__` or `__ne__`.

If a literal contains a place whose value cannot be copied implicitly,
its fit determines when that copy is attempted. On the left, convert
such a literal when it fits the right operand. On the right, a
definite misfit beside an operand other than a literal leaves the
literal without an expected type.
In the remaining cases, keep the left literal as inferred. A literal
on the right still takes the type of a list on the left for equality
and inequality, and has no expected type beside an array.
These choices preserve the order of a copy error and a type error.
The rules for comparing literals apply the new expectation only
to open literals. They keep each other operand as first inferred.
:::

```pins
MojoGrimoire.Parse.TyEnv.binary 16083515544589313094

MojoGrimoire.Parse.chooseBinary 8502822333000006616

MojoGrimoire.Check.testedSame 7750292160799278099

MojoGrimoire.Parse.stringCall 14546585952556259118

MojoGrimoire.Parse.TyEnv.heldCopy 13594151150020216059

MojoGrimoire.Parse.converts 522835092726115506

MojoGrimoire.Parse.TyEnv.compared 5862981747343959662

MojoGrimoire.Parse.borrowedOperand 15592028213812557815
```
