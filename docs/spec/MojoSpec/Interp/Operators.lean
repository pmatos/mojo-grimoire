import VersoManual
import MojoGrimoire.Interp.Operators
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Operators on values" =>

:::moduleDocs
:::

The values of numbers, truth values, text and sequences under the unary and
binary operators. `and` and `or` choose which operands to evaluate, and are
defined with the evaluation of expressions.

:::readable MojoGrimoire.Interp.Value.order MojoGrimoire.Interp.orderList MojoGrimoire.Interp.ordered
*Definition: the order of values.* Two numbers of one type
are ordered by value, where a NaN has no order beside any number, $`\mathsf{Bool}`s with $`\mathsf{False}` first,
and Strings by their text. The list values that hold arrays and lists
use lexicographic order. The first elements that differ
decide, and a list that is a prefix of the other comes first. A
comparison holds of two values in an order as its operator says: $`<`
when the first comes first, $`\le` unless it comes after, and $`==`
when neither comes first. Between two sequences, a pair of elements of which
one is a NaN counts as different for `==` and `!=`, and as equal for the
other four, which go on to the next pair.
:::

:::readable MojoGrimoire.Interp.divisionOf MojoGrimoire.Interp.zeroDivision MojoGrimoire.Interp.scalarBinary (pin := MojoGrimoire.Core.IntDivision.settled) (pin := MojoGrimoire.Core.IntOp.eval)
*Definition: arithmetic on integers.* An operator on two integers of one
type gives an integer of that type, computed exactly and then wrapped to its
width. The exponent of a power may have another integer type.
`/` rounds the exact quotient toward zero.

Three operations do not give a value. A power with a negative exponent fails
at run time. A shift by a count below zero or at least the width is outside
the subset. A division with no one result (`IntDivision.settled`) is too,
unless both operands are constant and the operator is `//` or `%`, whose
result is then the wrapped one.
A division of an integer by zero with `/` has no value even in compile-time code.
:::

:::readable MojoGrimoire.Interp.intBinary MojoGrimoire.Interp.literalBinary MojoGrimoire.Interp.computed (pin := MojoGrimoire.Core.wrap) (pin := MojoGrimoire.Core.IntOp.evalLiteral)
*Definition: operators that compute.* On two integer literals the result is
the exact one, itself a literal. An operation on literals that gives a
floating-point number, such as `7 / 2`, is outside the subset, and so is a
shift by a negative count. On two floating-point numbers the result is that
of floating-point arithmetic. On two $`\mathsf{Int}`s, or a literal and an
$`\mathsf{Int}`, the result is that of the integer type $`\mathsf{Int}`.

`&`, `|` and `^` on two $`\mathsf{Bool}`s, or on two boolean scalars, give
the conjunction, the disjunction and the exclusive disjunction.
:::

:::readable MojoGrimoire.Interp.binary
*Definition: binary operators.* An operator either computes or compares. A
comparison of two integer literals is exact. A literal beside an
$`\mathsf{Int}` becomes an $`\mathsf{Int}` first. Two floating-point
numbers compare by value, where `!=` alone holds of a NaN. Every other comparison
follows the order of the two values, and gives a $`\mathsf{Bool}`.
:::

:::readable MojoGrimoire.Interp.truthOf MojoGrimoire.Interp.asTruth
*Definition: truth values.* Under $`\texttt{\_\_bool\_\_}` a $`\mathsf{Bool}`
is itself. A number and an
integer literal are true when they are nonzero. A String or a list is
true when it is nonempty. Any other value has no truth value here, and testing it is
stuck.
A view is true when it has an element.
:::

:::readable MojoGrimoire.Interp.unary MojoGrimoire.Interp.invertedValue (pin := MojoGrimoire.Core.wrap) (pin := MojoGrimoire.Core.Number.cast?)
*Definition: unary operators.* Negation and inversion $`\sim v = -v - 1`
are exact on integer literals and wrap at the width of a typed integer.
Unary `+` gives its operand. Inversion of a $`\mathsf{Bool}` or a boolean
scalar negates it.
`not` negates the truth value of a built-in operand, and $`\mathsf{truth}`
gives it (`truthOf`). A conversion to a number type gives the converted
number, with $`\mathsf{True}` as $`1`. On a struct, `not` inverts what its
test gives (`invertedValue`). A struct's `__invert__` is a call.
:::

:::readable MojoGrimoire.Interp.constantExpr
*Definition: constant expressions.* An expression is constant when it is
made of numbers written in the program and operators alone.
:::

```pins
MojoGrimoire.Interp.Value.order 1280269636468864167

MojoGrimoire.Interp.orderList 11385344662032506347

MojoGrimoire.Interp.ordered 9554934326353934424

MojoGrimoire.Interp.divisionOf 17231151421166342218

MojoGrimoire.Interp.scalarBinary 16482512175562359302

MojoGrimoire.Core.IntDivision.settled 5630468028535701809

MojoGrimoire.Core.IntOp.eval 2220074028037188883

MojoGrimoire.Interp.intBinary 16226339519817402931

MojoGrimoire.Interp.literalBinary 2555642572593704936

MojoGrimoire.Interp.computed 15597528711156139508

MojoGrimoire.Core.wrap 7298779235526811806

MojoGrimoire.Core.IntOp.evalLiteral 7366511904533364640

MojoGrimoire.Interp.binary 2820894449969839602

MojoGrimoire.Interp.truthOf 18361551430578324442

MojoGrimoire.Interp.asTruth 3612781674530773324

MojoGrimoire.Interp.unary 14794933271900272909

MojoGrimoire.Interp.invertedValue 4295269515632919646

MojoGrimoire.Interp.constantExpr 7853166089197815420

MojoGrimoire.Core.Number.cast? 8603685692609129461

MojoGrimoire.Interp.zeroDivision 13363580998036596298
```
