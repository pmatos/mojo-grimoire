import VersoManual
import MojoGrimoire.Check.Binary
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.Binary`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Binary operations: readable blocks" =>

:::moduleDocs
:::

The checking of a binary operation, for `MojoGrimoire.Check.checkExprAs`,
which passes the checks of its operands.

A binary operation's misfit, found from its operands' forms, is reported
before they are read (`operandMisfit`), once they are typed; then its left
operand is checked, and its right one, as an argument of the operator's
method when it is one (`rightParamOf`), each read by reference where a
comparison takes it so (`byRef`), and the operation is typed
(`checkedBinaryTy`). The left operand of `and` and `or` is converted
with `__bool__` before the right operand is looked at, as Mojo
converts it: a type that lacks `__bool__`, found from the left
operand's form once it is typed, a literal checked in full, and then its
test (`leftTest`), also before the right operand's missing `__bool__`.
The left operand is read by reference, and copied before its test as
checking it as a value would copy it (`copiedValue`). When both operands have the same struct type
(`sameTest`), the operator gives the one that decides, and the left one,
unless its `__bool__` takes a `var` or `deinit` `self`, is copied only
once the right one is checked, after the right one's own errors
(`copiedLate`), and so is a list on the left of `and` or `or` beside a
list, which inference leaves untested; a `__bool__` of the wrong
number of operands comes before that copy. A right literal that
holds a place whose value is not implicitly copyable and that fits the
type of a left operand that holds no such place is converted, and the method's `violatedConstraint`
comes before its elements are built (`convertedConstraint`). A right operand of another operator that is a call that
returns a reference, and that the operator does not take by reference,
is copied once the operation is typed, as an argument's result is: its
misfit comes first. So are the places that a literal on the right
of such an operator copies, which Mojo converts to the type the
operator expects, and the copy of the left operand beside it, unless
the literal fits the left operand's type (`operandFit`): once the
literal's own expressions are typed (`typeB`), the operation's misfit
comes first. `+` and `*` read a list on their left by reference
(`readsSelf`), and `+` takes the list on its right by `var`, so
its copy comes first, before a misfit, and so do the places that a
literal on its right copies, unless the literal does not fit the list's
type, which `+` converts it to (`literalFits`): then the misfit comes
first. A literal on the left of a comparison or arithmetic
operation that holds a place whose value is not implicitly copyable
is built once both operands' own expressions are typed (`heldLeft`).
In arithmetic it is built on its own, so its errors, its copies among
them, come before the operator's misfit. The same holds in a comparison
unless the literal fits and is converted to the right operand's type.
In a comparison, a `List[u]()` on the right counts as a value of its
type for this conversion. A `Bool` compared with a literal
whose first element is an `Int`, a list, an array, a struct or `None`, or
that holds an empty literal, is a type mismatch,
before the literal's elements are built (`boolRhsMisfit`), but for one
that starts with an integer literal and holds only integer literals and
literals, which no initializer of `Bool` matches.

:::readable MojoGrimoire.Check.checkLogicTemps MojoGrimoire.Check.checkBinaryTemps
*Rule: lifetimes in logical operands.* The short branch releases
the cells due there, except any the skipped right operand would fill.
The branch that evaluates the right operand releases the cells due before
it and checks the right operand's own cleanups. After the branches join, a temporary cell or source slot that may have ended on one branch is possibly uninitialized. A literal
left Boolean selects its known exit state. This also applies when the
logical operator has no cleanup of its own. For an
ordinary binary operation the cleanups follow its operands.
:::

:::readable MojoGrimoire.Check.heldLeft
*Rule: how a literal on the left is built.* A literal on the left of a
comparison that holds a place whose value is not implicitly copyable
(`heldCopy`) is converted to the type of a right operand that is no
open literal when it fits it (`operandFit`), and is built on its own,
and checked in full before the comparison's misfit, when the right
operand is an open literal too, or has a known type that the literal
is not converted to or does not fit. Either way Mojo first
types both operands' own expressions, then builds the literal, so its
copies come after an error in the right operand and before the
comparison's misfit. A fit that is not known, and a right
operand whose type is not known, leave the comparison to the checks
without conversion.

A left literal that holds such a place in arithmetic is built on its
own. With `y: List[Int]` and `x: Int`, both `[y] - x` and `[y, y] + x`
require an implicit copy of `y` before the operator can apply. In
`[y, x] + x`, the elements already have incompatible types.
:::

:::readable MojoGrimoire.Check.convertedConstraint MojoGrimoire.Check.conversionConstraint
*Rule: a converted literal's constraint.* A literal on the right that
holds a place whose value is not implicitly copyable and that fits the
type of a left operand that holds no such place is converted, and when the comparison of that type
does not conform, the method's `violatedConstraint` is reported after
both operands' own expressions are typed and before the literal's
elements are built, so before the copies inside them.
:::

:::readable MojoGrimoire.Check.readsSelf
*Rule: a list on the left of `+` and `*`.* `List`'s `__add__` and
`__mul__` take a `read` `self`, so a list on the left of `+` or `*` is
read by reference, uncopied, as Mojo builds `ys + ys.copy()`
and `ys * 2`; the right operand of `ys + ys` is still copied, and since
`__add__` takes it by `var`, its copy comes before a misfit:
`xs + sameL(ys)` and `rl + [ys]` are `implicitCopy`. A literal
that does not fit the list's type (`literalFits`) is the misfit first:
`y + [y]`, with `y: List[Int]`, is `typeMismatch`.
:::

:::readable MojoGrimoire.Check.initializerLit MojoGrimoire.Check.boolRhsMisfit
*Rule: a literal compared with a $`\mathsf{Bool}`.* A literal on the right of a
comparison whose left operand is a $`\mathsf{Bool}` is the argument
`rhs` of the $`\mathsf{Bool}`'s method. One that holds an empty literal
at any depth has no type of its own, so the comparison is a
`typeMismatch`, as in `t == [[]]`, `t == [[], 1]`, `t == [[[]]]` and
`t == [True, []]`, unless it starts with an integer literal and holds
only integer literals and literals (`initializerLit`): Mojo
takes that one as an argument list of the $`\mathsf{Bool}`'s
initializers, which none matches, `noMatchingInit`, as in
`t == [1, []]` and `t == [1, [1], []]`, while `t == [1, x, []]` is a
type mismatch. One whose first element is an
$`\mathsf{Int}`, a list, an array, a struct or `None`, but no literal and no integer literal
expression, is that type mismatch too: `f >= [List[Int](), 0, []]` is a type
mismatch, not the empty literal's `invalidType`. The misfit comes once
the operands' own expressions are typed, so the copy inside
`f >= [ys + ys, []]` or `t == [[], ys + ys]` comes first. A literal that
holds no empty literal and starts with an integer literal, a
$`\mathsf{Bool}` or a literal is not yet specified here: Mojo
tries the initializers and gives `noMatchingInit` for `f >= [f, f]`.
:::

:::readable MojoGrimoire.Check.initializesBool MojoGrimoire.Check.boolInitSite MojoGrimoire.Check.literalInit MojoGrimoire.Check.expectLiteralArg MojoGrimoire.Check.expectLiteralArg_notBool
*Rule: a literal passed to a $`\mathsf{Bool}`.* A list literal passed
to a parameter of type $`\mathsf{Bool}`, of a function, of a method with
one overload or of an initializer, and in any convention, is taken as the
argument list of the $`\mathsf{Bool}`'s initializers when its elements
could initialize one: each element a $`\mathsf{Bool}`, as in `f([True])`,
`f([b])`, `f([x == 1])` and `f([a[0]])`, an integer literal, as in
`f([1, 2])` and `f([-1])`, or a literal whose own elements could, as in
`f([[1], [2]])` and `f([[True]])`. None matches, so the call is
`noMatchingInit`. The same holds for a function or a method named
`Array`, for an inner literal passed to a list or an array of
$`\mathsf{Bool}`s, `g([[1]])` with `g(a: List[Bool])` or
`g(a: Array[Bool, 1])`, and for `bs == [[True]]` and `p == [1]`, with `p`
a struct whose `__eq__` takes a $`\mathsf{Bool}`. A literal whose
elements have no type, `f([])`, differ, `f([1, x])`, or are of another
type, `f([x])` with `x: Int` and `f([a])` with `a` an array of
$`\mathsf{Bool}`s, is a `typeMismatch`; so is an element of a literal
that no type is expected for, `var y = [True, [1]]`. This misfit comes as
an implicit copy does: after the misfit of a later argument,
`f([1], 3 == 3)` with an $`\mathsf{Int}` second parameter, or of a later
element of the same literal, `bs == [[1], [x]]`, both a `typeMismatch`;
before a later copy and after an earlier one. One inside a call that is
an argument comes where that call is typed: `h(f([1]), s)` is
`noMatchingInit`. A literal passed to a parameter of another type fits
it as any argument does.
:::

:::readable MojoGrimoire.Check.emptyMisfit MojoGrimoire.Check.rejectEmpty
*Rule: a literal holding an empty literal, as an argument.* A literal
with no written type that holds an empty literal, passed to a parameter
that is neither a list nor an array, fits no initializer of the
parameter's type. Passed to a $`\mathsf{Bool}`, other than to an
overloaded method, it is `noMatchingInit` when it starts with an integer
literal and every element is a literal, as in `f([1, []])`,
`f([1, [1], []])` and `g([[1, []]])`, and this misfit comes as the one
above does: `g([[1, []], [x]])` is a `typeMismatch`. Any other is a
`typeMismatch`: `f([[], 1])`, `f([1, x, []])` and `f([True, []])`. The
misfit comes once the literal's elements are typed.
:::

:::readable MojoGrimoire.Check.checkBinary (pin := MojoGrimoire.Check.structMisfit)
*Rule: binary operations.* `checkExprAs` checks a binary operation by
`checkBinary`, passing it the checks it makes of the two operands, so
that this rule lives outside the mutual block of expressions. Its checks
are:

* a constraint that a right held-copy literal that fits the type of a
  left operand that holds no such place violates (`convertedConstraint`)
  is reported after both
  operands' own expressions are typed and before its elements are built,
  so before their copies;
* a misfit found from the operands' forms (`operandMisfit`), or a
  literal that a $`\mathsf{Bool}` cannot take (`boolRhsMisfit`), is reported
  before they are read, once both are typed by `typeArg`, but a literal on
  the left that is built on its own (`heldLeft`) is checked in full
  instead, so that its own errors, its copies among them, come first,
  and so is a literal on the left of `and` or `or`. For `and` and `or`,
  the left operand's test (`leftTest`) comes between the two, before the
  right operand is typed;
* when the left literal is one that `heldLeft` builds, converted or not,
  and the check fails in the type phase, both operands' own expressions
  are typed first (`typedFirst`), so an error in the right operand comes
  before the literal's copy;
* the right operand of an operator whose left operand is an integer
  literal expression (`intLiteral`), but `and` and `or`, is passed as to
  a `read` $`\mathsf{Int}` parameter of a method with several overloads:
  one that is no $`\mathsf{Int}` is `noMatchingMethod`. A literal on
  the right of a comparison that converts it to the type of an array or a
  list on the left, and that inference gave that type, is passed as the
  method's `other` parameter of that type (`rightParam`);
* an operand compared as an array or a list, a place or a call that
  returns a reference, is read by reference, uncopied (`byRef`), and so is a list on the left of `+` and `*` (`readsSelf`): the left operand first, then the right one, with the checks that
  a comparison without conversion when `keepsBefore` holds
  (`Before.rightParam`);
* the left operand of `and` and `or` is converted with `__bool__`
  before the right operand is looked at: a type that lacks
  `__bool__`, found from its form once it is typed (`leftLacks`), and,
  once it is checked, by reference and then copied as its value would be
  (`copiedValue`), its test (`leftTest`). When both operands have the
  same struct type (`sameTest`), a `__bool__` whose signature fails to
  resolve, such as one of the wrong number of operands, `arityMismatch`,
  reports that error once the left operand is checked, before its copy
  (`structMisfit`). The left one is copied only once the
  right one is checked, unless its `__bool__` takes a `var` or `deinit`
  `self` (`copiedLate`), and an `out` or `deinit` `self` is rejected only
  then (`leftConvention`). So is a list on the left beside a list, which
  inference leaves untested. So the late copy of the left operand into
  the result (`copiedLate`), for a `__bool__` that does not take a
  `var` or `deinit` `self`, comes after both operands' own errors and
  the left operand's test, in a subscript's index as outside it:
  `pz(t1 or t2)`, with a `mut self` `__bool__` and `t1` a `read`
  parameter, is `immutablePlace`;
* a right operand of an operator other than `and` and `or` that is a
  call that returns a reference (`returnsRef`), and that is not read by
  reference nor the right operand of `+` beside a list (`readsSelf`), is
  checked by reference and copied only once the operation
  is typed, as an argument's result is: with `x` an $`\mathsf{Int}`,
  `x + same(m)` is the misfit, and `x + idM(m)` the copy inside it;
* a literal on the right of such an operator, with no parameter of its
  own, is converted to the type the operator expects, and when it does
  not fit the left operand's type (`operandFit`; beside a list on the
  left of `+`, only when it is known not to fit the list's type,
  `literalFits`), once its own
  expressions are typed (`typeB`), the operation's misfit comes before
  the places that it copies and the copy of the left operand beside it,
  which is read by reference first (`copyLast`);
* once both operands are checked, the operation is typed as
  `checkedBinaryTy` says, which checks the test of a struct operand on
  the right of `and` and `or`.
:::

:::readable MojoGrimoire.Check.unaryOperandMisfit MojoGrimoire.Check.methodUnaryTy MojoGrimoire.Check.methodUnaryTy_of_not_invert
*Rule: the result of a unary operator, once its operand is checked.* A
method that the operand's type lacks is `missingMethod`; otherwise the
result is `unaryTy`'s. $`\mathsf{not}` on the test of a struct by its
`__bool__` that inference made (`UnOp.invert`), also with releases
around it, applies the $`\mathsf{\_\_invert\_\_}` of what the test gives
(`invertTy`): an $`\mathsf{Int}` gives an $`\mathsf{Int}`, a
$`\mathsf{Bool}` its negation, and a struct its method's result. A
result without one is `missingMethod`, a method whose `self` is `mut` is
`immutablePlace`, and one that takes another number of operands is
`arityMismatch`. The misfit is found from the operand's type before the
operand is checked (`unaryOperandMisfit`), and on an operand that is no
such test the result is `unaryTy`'s (`methodUnaryTy_of_not_invert`).
:::

```pins
MojoGrimoire.Check.checkLogicTemps 10592251321426413413

MojoGrimoire.Check.checkBinaryTemps 17751410868260954670

MojoGrimoire.Check.heldLeft 9652590236561042709

MojoGrimoire.Check.readsSelf 8923632973696637579

MojoGrimoire.Check.initializerLit 16838533993984921838

MojoGrimoire.Check.boolRhsMisfit 8541837579043754099

MojoGrimoire.Check.boolInitSite 16484674487356554342

MojoGrimoire.Check.literalInit 2889724054593848437

MojoGrimoire.Check.emptyMisfit 7121857518956311464

MojoGrimoire.Check.rejectEmpty 6688871182520544008

MojoGrimoire.Check.initializesBool 539188952883306916

MojoGrimoire.Check.expectLiteralArg 11647629737229008436

MojoGrimoire.Check.expectLiteralArg_notBool 5972446331926751375

MojoGrimoire.Check.checkBinary 13962047704456459777

MojoGrimoire.Check.structMisfit 12466636300393603242

MojoGrimoire.Check.methodUnaryTy 6478928700362987877

MojoGrimoire.Check.convertedConstraint 2210411593374791807

MojoGrimoire.Check.conversionConstraint 14867411479822687685

MojoGrimoire.Check.unaryOperandMisfit 9620977725649584197

MojoGrimoire.Check.methodUnaryTy_of_not_invert 8110415850885734035
```
