import VersoManual
import MojoGrimoire.Check.BoolCompare
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Literals compared with Booleans" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.initializerLit MojoGrimoire.Check.initializesBool
*Definition: the elements of a Boolean initializer.* A literal can reach
the initializers of `Bool` even though none accepts it. An array literal
whose elements have a common type can do so when its elements are
Booleans or literal expressions of numbers, also inside nested arrays.
Thus `[b]` with `b: Bool`, `[1 + 1]`, `[1.5]` and `[[True]]` qualify. An `Int`
variable in `[x]` and an array variable in `[a]` do not. A literal
expression of a number, or a list literal containing only such expressions
and list literals down to any depth, is an `initializerLit`.
:::

:::readable MojoGrimoire.Check.boolArguments MojoGrimoire.Check.boolInputs MojoGrimoire.Check.boolConversion
*Rule: converting a literal.* A list or array comparison converts a
literal to the expected sequence type element by element. A different
array length or another incompatible element rules out the conversion.
Where a literal must initialize a `Bool`, each of its elements must be
a Boolean or a literal that itself initializes one. If a literal starts
with an array literal and has further elements, they must have that
same array type. A leading
literal expression of a number followed only by such expressions
and list literals of them reaches the initializers even with an empty
literal inside, as in `[1, []]` and `[1.5, [1], []]`.

No initializer takes these elements. This gives `noMatchingInit` for
`b == [1]`, `[b, b] < b`, `a == [[True]]` with `a = [True]`, and
`[[1]] == bs` with `bs: List[Bool]`. A literal that cannot reach the
initializers gives `typeMismatch`, as in `b == [x]`, `b == [True, []]`
and `b == []`. On the left an untyped literal retains its own error,
as in `[] == b`, which gives `invalidType`. A literal built on its own
on the left also keeps its copy error. For example, `[[a]] == a` gives
`implicitCopy` when `a` is an array of Booleans.
:::

:::readable MojoGrimoire.Check.boolLhsMisfit MojoGrimoire.Check.boolRhsMisfit
*Rule: the two operands.* A literal on the right is the argument of
the comparison method. A literal on the left takes its expected type
from the right operand unless that too is an open literal. When a
struct supplies the reflected comparison, its parameter supplies the
expected type. Thus `[[1]] == s` reaches the same Boolean initializers
when `s.__eq__` takes a `Bool`. A literal cannot supply a `mut`
argument. A receiver taken by `mut self` must be a mutable place,
and a copy that `var self` requires precedes the failed initialization.

The conversion follows the operands' own type errors and precedes
their reads. An undeclared name in `b == [z]` gives `unknownVariable`.
The negative index in `bs[-1] >= [[3]]` comes too late to displace
`noMatchingInit`.
:::

```pins
MojoGrimoire.Check.initializerLit 10185515277588154198

MojoGrimoire.Check.initializesBool 16069336262141959591

MojoGrimoire.Check.boolArguments 819796363123058161

MojoGrimoire.Check.boolInputs 11843413395899427758

MojoGrimoire.Check.boolConversion 14774923633487119383

MojoGrimoire.Check.boolLhsMisfit 12847853431273941103

MojoGrimoire.Check.boolRhsMisfit 8740601225873800422
```
