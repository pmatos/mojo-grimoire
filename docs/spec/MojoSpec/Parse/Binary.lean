import VersoManual
import MojoGrimoire.Parse.Binary
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Choosing a binary operation" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.typeComparison
*Rule: comparing types.* $`T == U`, where both name a type, tells whether they
name the same one, whatever methods the two types have. $`T != U` is its
opposite. The names of traits, of modules and of generic types without their
parameters cannot be compared.
:::

:::readable MojoGrimoire.Parse.joinedTraits
*Rule: joining traits.* `Copyable & Movable` as a value is a composition of traits, which can
be joined with another trait. A trait has no other operator.
:::

:::readable MojoGrimoire.Parse.TyEnv.binary MojoGrimoire.Parse.meetsVector MojoGrimoire.Parse.TyEnv.operation (pin := MojoGrimoire.Parse.chooseBinary) (pin := MojoGrimoire.Check.testedSame) (pin := MojoGrimoire.Parse.stringCall) (pin := MojoGrimoire.Parse.TyEnv.heldCopy) (pin := MojoGrimoire.Parse.converts) (pin := MojoGrimoire.Parse.TyEnv.compared) (pin := MojoGrimoire.Parse.borrowedOperand)
First infer the operands independently. An integer literal beside a number
then takes the number's type (`balanced`), and an operation on two integer
literals is computed exactly (`foldBinary`). When `and` or `or` returns
one of two operands of the same type, it keeps that type, where a quoted
literal counts as a `String`. Otherwise
each operand is tested for truth and the result is a `Bool`.

For other operators, consider methods of the left operand and reflected
methods of the right operand, where a quoted literal fits a `String`
parameter. A list literal may acquire its expected
type from either candidate. Check whether each argument can be passed
by the required convention. A selected call evaluates both operands
from left to right, including when its receiver is the second operand.
Some methods, such as `__truediv__`, resolve their signature before their
operands are typed. When that resolution fails beside an operand with no
type, the operation is that operand alone, whose own error comes first.
Comparisons borrow transfers when the method borrows them. The receiver of the
method keeps its own type, and only the other operand converts, as an
argument does. A third parameter of `__pow__` takes its default.

If no declared method applies, addition, repetition with `*` and
comparisons on a String or a quoted literal use that receiver and borrow
both operands. The sum of two quoted literals is the literal of their
joined text, and so is its type. An open list literal on the right of
`*` repeats the text as an `Int`. A number
can require a list literal on the other side to supply a number of its type. A literal of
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
`==` and `!=` between the names of two types come before all this, then those on
an optional value, by the rule of optional values, those on a view next, by the rule
of views, and then those on two lists or arrays of views of a text, by the rule of
their elements. An operator with a vector as an operand is one on vectors, unless a struct of
the program is on the left, whose own method decides, or is on the right and declares a reflected
method that takes the vector (`meetsVector`). Two
lists or arrays whose elements have operators of their own are compared as the
section on the operations of lists says (`sequenceComparison`). The operators of a
pointer are those that the section on inference for pointers gives.
Braces and list literals beside a struct with several declarations of the operator's method are
the argument of a call of overloads (`TyEnv.openOperation?`), so they can be `ambiguousCall`.
:::

:::readable MojoGrimoire.Parse.TyEnv.wrongReference
*Rule: operands of a `mut` parameter.* A `mut` parameter takes the place itself. A
variable of another type does not fit it, even if its value would convert, and a
method on the other side may be chosen.
:::

:::readable MojoGrimoire.Parse.textBinary
*Rule: operators on views of a text.* When an operand of `+`, `*` or a comparison is a view
of a text or a `StaticString`, the operator is the one of texts and the other operand may be any
text. A sum is a new `String`.
:::

:::readable MojoGrimoire.Parse.placedOperator
*Definition: an operator that is told its place.* Where a method asks for the place of its
call, that place stands beside the left operand, or beside the right one when the left is a literal.
The operator calls the copy of the method that takes the place, whichever operand has the
method, with the two operands in their order.
:::

:::readable MojoGrimoire.Parse.unaryCall
*Definition: unary operators.* `-x`, `+x` and `~x` on a struct that declares
the method of the operator are calls of that method. `not x` inverts what
the `__bool__` of a struct gives. The signs and `~` of a vector act on each lane. On any other operand the operator is the
one of numbers and Booleans, and `not` borrows a transfer.
:::

```pins
MojoGrimoire.Parse.TyEnv.binary 17757793224111801898

MojoGrimoire.Parse.chooseBinary 16708164223281695231

MojoGrimoire.Check.testedSame 17294357736398182864

MojoGrimoire.Parse.stringCall 11573717096956884925

MojoGrimoire.Parse.TyEnv.heldCopy 8111955898045883761

MojoGrimoire.Parse.converts 9795549199572113253

MojoGrimoire.Parse.TyEnv.compared 9335837640776738797

MojoGrimoire.Parse.borrowedOperand 14513279245883313952

MojoGrimoire.Parse.placedOperator 1798370829057186969

MojoGrimoire.Parse.unaryCall 11852180798359755696

MojoGrimoire.Parse.textBinary 5786332389054308693

MojoGrimoire.Parse.TyEnv.wrongReference 15417317077456971782

MojoGrimoire.Parse.typeComparison 14503312865260454932

MojoGrimoire.Parse.joinedTraits 14882166997186008000

MojoGrimoire.Parse.meetsVector 5944924550616983950

MojoGrimoire.Parse.TyEnv.operation 2095905756279770366
```
