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
A view has `__eq__`, `__ne__` and `__bool__`, and a view of a text
what the operations on texts allow.
:::

:::readable MojoGrimoire.Check.lackedMethod
*Rule: the name of a type as an operand.* A method that a type lacks is
`missingMethod`. The name of a type $`T` lacks every method, but when $`T`
itself has the method, the error is that the name is no value of $`T`:
`Int + 1` is `typeMismatch`, and `A + 1` is `missingMethod` for a struct `A`
without `__add__`. The equality of a `String` or an `Optional` and the power of a number have
several overloads, so none of them fits, `noMatchingMethod`. The name of a generic type
without its arguments cannot be compared, `invalidType`.
The name of a function without its parameters lacks every method: `gen + 1` and `gen == gen` are
`missingMethod`.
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

:::readable MojoGrimoire.Check.binaryResult
*Definition: the result of an operator.* The result of an operator that
computes has the type of its left operand when that is a number, or a $`\mathsf{Bool}` under a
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

:::readable MojoGrimoire.Check.binaryConstraint
*Rule: an operator that a number type lacks.* An operator on two numbers
whose types it accepts can still be one that their type lacks
(`hasOperator`). That is `violatedConstraint` of the type of the left operand,
found at instantiation, after every error in the types. Every number type has
the six comparisons.
:::

:::readable MojoGrimoire.Check.viewOperandMisfit
*Rule: a view beside a list.* A view on the right of an operator that the list or the
array on its left has is `typeMismatch`, as a view converts to neither. `==` and `!=` take the
two, and compare the list as a view.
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
*Definition: indices with a known value.* An index made only of integer literals and
numbers written in the program, the signs, inversion, $`+`, $`-`, $`\times`, `//` and `%` has a value that Mojo
computes when it compiles the program, with the same integer arithmetic
as a run.
:::

:::readable MojoGrimoire.Check.intLiteral MojoGrimoire.Check.literalNumber MojoGrimoire.Check.literalNumTy? MojoGrimoire.Check.numLiteral MojoGrimoire.Check.overloadsLiteral MojoGrimoire.Check.leftLiteral MojoGrimoire.Check.plainConstant MojoGrimoire.Check.copiedConstant
*Literals of numbers.* An integer literal, or an expression made only of
them, the signs, inversion, arithmetic, bitwise operators and shifts, has the type `IntLiteral`, whose operators
have several overloads too. So has a floating-point literal. On the left of
any operator but `and`, `or`, `**` and `@`, which no number has, a literal makes a misfit of the right
operand `noMatchingMethod`. A floating-point literal has no operator on bits itself. It is a `Float64`
there, with one overload, so `1.5 & "a"` is `typeMismatch`. A constant that is made of more than literals of numbers, such as
$`\mathsf{True}` or `Int(3)`, is copied for a `var` parameter, unless a float of a type of its own, a
conversion of a number, or a `Bool` made by name, `Bool(True)`, is part of it.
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

:::readable MojoGrimoire.Check.structOperand
*Rule: a struct on the right of a number.* No number has an operator that takes a
struct, so `1 - s` is a `typeMismatch`, before anything in the left operand is copied.
The operator `**` has several methods for a number, so it is `noMatchingMethod`
there.
:::

```pins
MojoGrimoire.Check.hasMethod 458673647689357287

MojoGrimoire.Check.boolLiteralMisfit 7548574162988841886

MojoGrimoire.Check.binaryResult 12140789799041336058

MojoGrimoire.Check.testedSame 17294357736398182864

MojoGrimoire.Check.builtinTested 18213810431836506941

MojoGrimoire.Check.testable 17857689661648830403

MojoGrimoire.Check.binaryTy 17569585329714693508

MojoGrimoire.Check.unaryTy 9045397535801500639

MojoGrimoire.Check.operatorArity 4946874952744500260

MojoGrimoire.Check.methodOnlyOperator 93320746387488202

MojoGrimoire.Check.operatorMisfit 13601727014169234870

MojoGrimoire.Check.constInt 11256863223324799620

MojoGrimoire.Check.invertible 10386642559422121489

MojoGrimoire.Check.invertTy 10672141769713259517

MojoGrimoire.Check.inferredOperatorArity 11698376067999675064

MojoGrimoire.Check.repeatMisfit 8209827756238578223

MojoGrimoire.Check.malformedRepeat 12918188295986796944

MojoGrimoire.Check.StringOp.ofMethod 344701599592417578

MojoGrimoire.Check.textual 13132904508370128358

MojoGrimoire.Check.decidingTy 4798938459190285267

MojoGrimoire.Check.binaryConstraint 9520996618406410528

MojoGrimoire.Check.intLiteral 5703673939411129637

MojoGrimoire.Check.literalNumTy? 9730629463759670394

MojoGrimoire.Check.numLiteral 4924625886789154198

MojoGrimoire.Check.leftLiteral 15958955585810839735

MojoGrimoire.Check.lackedMethod 3655272503954954183

MojoGrimoire.Check.literalNumber 6106971553263573336

MojoGrimoire.Check.plainConstant 4735012543910441042

MojoGrimoire.Check.copiedConstant 14008577566422343298

MojoGrimoire.Check.viewOperandMisfit 16987274043016074559

MojoGrimoire.Check.structOperand 8450605481845871654

MojoGrimoire.Check.overloadsLiteral 12726376799799728359
```
