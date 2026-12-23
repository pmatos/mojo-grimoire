import VersoManual
import MojoGrimoire.Check.Operators
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.Operators`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Operators: readable blocks" =>

:::moduleDocs
:::

The types and constant values of operators, which validation gives the
operands of a unary or a binary operator, and the indices that Mojo
computes when it compiles the program. The type of a binary operator's
result, whatever its operands, is also what inference gives it, but for
`and` and `or` on two operands of the same type that they give
(`testedSame`). A `Bool`
compared with an empty literal is a type mismatch, found from the forms
of the operands before they are read. Mojo checks the operand count
and any result requirement when it resolves an operator method's signature
(`operatorMisfit`).

:::readable MojoGrimoire.Check.hasMethod (pin := MojoGrimoire.Check.StringOp.ofMethod)
*Definition: the methods of a type.* Of the methods that operators and
calls need, an $`\mathsf{Int}` has every one but `__call__`. A
$`\mathsf{Bool}` has the comparisons and `__bool__`, and no arithmetic
or negation. A stored String has its methods for text and conversions,
its comparisons and additions. A request for a positional length,
index or slice receives its own diagnostic. A list has `__add__`, `__mul__`, `__eq__`, `__ne__` and
`__bool__`. An array has the comparisons only. A struct has the methods
it declares and those its comparison traits supply. A function value has
`__call__` only. `None` has none, nor has $`?`. A quoted literal has
the members of its own type (`literalHasMember`).
A view has `__eq__`, `__ne__` and `__bool__`.
:::

:::readable MojoGrimoire.Check.binaryMethod MojoGrimoire.Check.reflectedMethod MojoGrimoire.Check.unaryMethod
*Definition: the method of an operator.* $`a + b` calls `__add__` on
$`a`, and likewise `__sub__`, `__mul__`, `__floordiv__`, `__mod__`,
`__truediv__` and `__pow__` for $`-`, $`\times`, `//`, `%`, `/` and `**`;
`__and__`, `__or__`, `__xor__`, `__lshift__` and `__rshift__` for `&`, `|`,
`^`, `<<` and `>>`; $`<`, $`\le`, $`>`, $`\ge`, $`==`
and $`!=` call `__lt__`, `__le__`, `__gt__`, `__ge__`, `__eq__` and
`__ne__`. The reflected method of a binary operator, called on its right
operand, has an `r` before the operation, as `__radd__` and `__rlshift__` do; `__gt__`, `__ge__`,
`__lt__` and `__le__` for $`<`, $`\le`, $`>` and $`\ge`; and `__eq__`
and `__ne__` for $`==` and $`!=`. Negation calls `__neg__`, unary `+` calls
`__pos__`, a conversion the initializer of its type, and
$`\mathsf{not}`, $`\mathsf{truth}`, $`\mathsf{and}` and $`\mathsf{or}`
call `__bool__` on each operand.
:::

:::readable MojoGrimoire.Check.compares
*Definition: comparisons.* $`<`, $`\le`, $`>`, $`\ge`, $`==` and $`!=`
compare.
:::

:::readable MojoGrimoire.Check.boolLiteralMisfit
*Rule: a $`\mathsf{Bool}` compared with an empty literal.* When the left
operand of $`<`, $`\le`, $`>`, $`\ge`, $`==` or $`!=` is a
$`\mathsf{Bool}` and the right one is an empty literal with no type,
the literal is the argument `rhs` of the $`\mathsf{Bool}`'s method,
which Mojo cannot convert to a $`\mathsf{Bool}`: a type
mismatch, found from the operands' forms before they are read.
A nonempty literal may reach the initializers of $`\mathsf{Bool}`
(`boolRhsMisfit`). An empty literal on the left has no type at all.
:::

:::readable MojoGrimoire.Check.computes MojoGrimoire.Check.binaryResult
*Definition: the result of an operator.* An operator computes when it is no
comparison and neither $`\mathsf{and}` nor $`\mathsf{or}`. Its result has the
type of its left operand when that is a number, or a $`\mathsf{Bool}` under a
bitwise operator, and is an $`\mathsf{Int}` otherwise, where the operation is an
error. Every other operator gives a $`\mathsf{Bool}`. Inference types an
expression by it, but for $`\mathsf{and}` and $`\mathsf{or}` on two operands of
the same tested type.
:::

:::readable MojoGrimoire.Check.testedSame MojoGrimoire.Check.builtinTested MojoGrimoire.Check.testable MojoGrimoire.Check.textual
*Definition: tested operands.* $`\mathsf{and}` and $`\mathsf{or}` on two
operands of the same type give the operand that decides, of that type,
when it is a struct, a number, a `String` or a list. A quoted
literal is tested as the `String` that it becomes when it is chosen
(`textual`), so two text operands give a `String`.
The truth tests of a number, a String and a list depend on whether
the number is nonzero, the String contains text or the list contains
elements.
A view is tested as a list is.
:::

:::readable MojoGrimoire.Check.decidingTy MojoGrimoire.Check.binaryTy MojoGrimoire.Check.unaryTy
*Rule: operators.* Arithmetic, a bitwise operator and a shift take two
numbers of one type and give a number of it, but the exponent of `**` may
have another number type. The bitwise operators also take two
$`\mathsf{Bool}`s and give one.
$`<`, $`\le`, $`>`, $`\ge`, $`==` and $`!=`
take two values of the same type, a number type or $`\mathsf{Bool}`,
and give a $`\mathsf{Bool}`; $`\mathsf{and}` and $`\mathsf{or}` give
the type of two operands of the same tested type (`testedSame`), where
a quoted literal counts as a `String` (`decidingTy`), and otherwise take
and give $`\mathsf{Bool}`. The signs take a number and keep its type. A conversion takes a number or a
$`\mathsf{Bool}`, and any other operand is `noMatchingInit` of its type.
$`\mathsf{not}` and $`\mathsf{truth}` take a
$`\mathsf{Bool}`, a number, a `String`, a quoted literal or a
list, and give a $`\mathsf{Bool}` (`testable`).
:::

:::readable MojoGrimoire.Check.hasOperator MojoGrimoire.Check.binaryConstraint
*Rule: the operators that a number type has.* An operator on two numbers
whose types it accepts can still be one that their type lacks. That is
`violatedConstraint` of the type of the left operand, found at
instantiation, after every error in the types.

- An integer type has every operator, with an exponent of an integer type.
- The boolean scalar has `&`, `|` and `^` alone.
- A floating-point type has `+`, `-`, `*`, `/`, `//`, `%` and `**`. The
  exponent has any integer type, or, for a type of at least 16 bits, the
  type of the base.
- The special floating-point types have `*` alone.

Every number type has the six comparisons.
:::

:::readable MojoGrimoire.Check.hasConversion MojoGrimoire.Check.unaryConstraint
*Rule: the signs and conversions that a number type has.* The boolean scalar
and the special floating-point types have neither sign, and no
floating-point type has `~`. A conversion that a type lacks is
`violatedConstraint` too: of a $`\mathsf{Bool}` to a floating-point type
other than `Float64`, of a floating-point number of 8 bits to an integer
type, the boolean scalar or `Float4_e2m1fn`, and of a floating-point literal
to an integer type or the boolean scalar.
:::

:::readable MojoGrimoire.Check.inferredOperatorArity MojoGrimoire.Check.operatorArity MojoGrimoire.Check.methodOnlyOperator MojoGrimoire.Check.operatorMisfit MojoGrimoire.Check.repeatMisfit MojoGrimoire.Check.malformedRepeat
*Rule: the operands of an operator method.* Count every parameter except
an `out` parameter. A wrong count gives `arityMismatch`, even on a method
that inference never calls.

- `__pos__`, `__neg__`, `__invert__`, `__bool__`, `__await__` and
  `__mlir_i1__` take one operand.
- `__eq__`, `__ne__`, `__lt__`, `__le__`, `__gt__`, `__ge__`,
  `__is__`, `__isnot__` and `__contains__` take two.
- `__add__`, `__sub__`, `__mul__`, `__matmul__`, `__truediv__`,
  `__floordiv__`, `__mod__`, `__lshift__`, `__rshift__`, `__and__`,
  `__or__` and `__xor__` take two, as do their reflected and in-place
  forms, such as `__rsub__` and `__isub__`.
- `__pow__` and `__ipow__` take two or three. `__rpow__` takes two.

Mojo reserves the names in this list for methods, except for
`__await__` and the in-place forms (`methodOnlyOperator`). A free
function named `__pow__` therefore gives `notAMethod` with one, two
or three operands.

Inference calls the methods of arithmetic, the bitwise operators and the
shifts, with their reflected and in-place forms, the six comparisons from
`__eq__` to `__ge__`, and `__neg__`, `__pos__`, `__bool__` and
`__invert__`. The count of `__pow__` and `__ipow__` is not fixed, so they
are not among the methods of `inferredOperatorArity`.

After its operand count fits, `__mlir_i1__` requires the result
`__mlir_type.i1`. No type in the subset is that type. An omitted result,
`Bool`, `Int`, `None`, a reference or an `out` result all give
`invalidReturn`, even when the method is unused.

An in-place method with two operands must omit its result or return
`None`. This also holds for `__ipow__` with three operands. A value of
any other type or
a reference, even to `None`, gives `invalidReturn`. This applies to
`__iadd__`, `__isub__`, `__imul__`, `__itruediv__`, `__ifloordiv__`,
`__imod__`, `__ipow__`, `__imatmul__`, `__ilshift__`, `__irshift__`,
`__iand__`, `__ior__` and `__ixor__`. Mojo reports these errors at
the first lookup of the method or, for an unused method, after the
functions' bodies. If a second declaration has either error, an
invalid receiver or a missing input type, lookup resolves that
declaration after the first signature. A redefinition
already present takes precedence over a later declaration.
:::

:::readable MojoGrimoire.Check.constInt
*Definition: constant indices.* An index made only of integer literals and
numbers written in the program, the signs, inversion, $`+`, $`-`, $`\times`, `//` and `%` has a value that Mojo
computes when it compiles the program, with the same integer arithmetic
as a run.
:::

:::readable MojoGrimoire.Check.intLiteral MojoGrimoire.Check.literalNumTy? MojoGrimoire.Check.numLiteral MojoGrimoire.Check.leftLiteral
*Literals of numbers.* An integer literal, or an expression made only of
them, the signs, inversion, arithmetic, bitwise operators and shifts, has the type `IntLiteral`, whose operators
have several overloads too. So has a floating-point literal. On the left of
any operator but `and`, `or` and `**`, a literal makes a misfit of the right
operand `noMatchingMethod`.
:::

:::readable MojoGrimoire.Check.invertible MojoGrimoire.Check.invertTy
*Definition: inversion.* A number and a
$`\mathsf{Bool}` have an $`\mathtt{\_\_invert\_\_}`; a struct has one
when it declares it (`invertible`). Direct inversion `~x` uses the
method of `x`. A struct's `not x` uses that of its test result
(`invertTy`). $`\sim v` of a number has its type, the negation of a $`\mathsf{Bool}` a
$`\mathsf{Bool}`, and a struct's `__invert__` its result. A type without
one is `missingMethod`, a method that takes another number of operands is
`arityMismatch`. A method with `mut self` needs a mutable receiver.
A test result is a temporary, so that case gives `immutablePlace`.
:::

```pins
MojoGrimoire.Check.hasMethod 10180643357037709369

MojoGrimoire.Check.binaryMethod 5500291078455933964

MojoGrimoire.Check.reflectedMethod 16144173623325949075

MojoGrimoire.Check.unaryMethod 15350671177577942741

MojoGrimoire.Check.compares 801022328865465453

MojoGrimoire.Check.boolLiteralMisfit 4504364688868228275

MojoGrimoire.Check.binaryResult 1617513343782405464

MojoGrimoire.Check.testedSame 7349263070335751253

MojoGrimoire.Check.builtinTested 8695270851864399858

MojoGrimoire.Check.testable 12644706905414962643

MojoGrimoire.Check.binaryTy 3769984714583461999

MojoGrimoire.Check.unaryTy 15484111193850511968

MojoGrimoire.Check.operatorArity 10672225867324391013

MojoGrimoire.Check.methodOnlyOperator 8777446190156269957

MojoGrimoire.Check.operatorMisfit 17224459516002925283

MojoGrimoire.Check.constInt 8535554933741229963

MojoGrimoire.Check.invertible 5204946369806972744

MojoGrimoire.Check.invertTy 2342334840211338415

MojoGrimoire.Check.inferredOperatorArity 15906790980712143704

MojoGrimoire.Check.repeatMisfit 5158641432899890082

MojoGrimoire.Check.malformedRepeat 9456314396589147337

MojoGrimoire.Check.StringOp.ofMethod 12507830860006370890

MojoGrimoire.Check.textual 1202598586125583326

MojoGrimoire.Check.decidingTy 3203391483379268277

MojoGrimoire.Check.computes 2034728541663097019

MojoGrimoire.Check.hasOperator 8809770002015213436

MojoGrimoire.Check.binaryConstraint 2487409680375214361

MojoGrimoire.Check.hasConversion 17803087905973442741

MojoGrimoire.Check.unaryConstraint 2405281348952153370

MojoGrimoire.Check.intLiteral 14183847229073310316

MojoGrimoire.Check.literalNumTy? 4726920074813192933

MojoGrimoire.Check.numLiteral 15312918610840750280

MojoGrimoire.Check.leftLiteral 588714201547373592
```
