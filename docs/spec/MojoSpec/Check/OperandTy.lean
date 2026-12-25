import VersoManual
import MojoGrimoire.Check.OperandTy
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The type of an operand" =>

:::moduleDocs
:::

The type of an operand is needed before the operand is read: an operator or a
call looks up its method by it.

:::readable MojoGrimoire.Check.calledResult?
*Definition: the result of a call of a function value.* What $`h(\ldots)` gives has
the result type that the function type of $`h` names. A member taken from it is one
of a value with that type.
:::

:::readable MojoGrimoire.Check.operandTy MojoGrimoire.Check.operandTy.formTy MojoGrimoire.Check.operandTy.argumentTy MojoGrimoire.Check.operandTy.rangeElem MojoGrimoire.Check.operandTy.sameTy MojoGrimoire.Check.operandTy.formTys (pin := MojoGrimoire.Check.declaredResult) (pin := MojoGrimoire.Check.iterationResult) (pin := MojoGrimoire.Check.rangeMethod) (pin := MojoGrimoire.Check.rangeMethodBuilder)
*Definition: the type of an operand from its form.* The type of an
operand is found, without checking or reading it, from its form: a
literal's, a place's type, the result of the function, struct or method
it calls, the literal that a literal's copy or a sum of literals gives
(`StringOp.literalResult`, `formTys`), an $`\mathsf{Int}` for the built-in `len` that nothing hides,
the range type selected by the number of bounds and the scalar type
of the first bound of the built-in `range` (through open literals and
including the result of a call through a function value),
the same range type for `iter` or its element type for `next`
(again including an argument supplied by a function value,
even through inversion), the element type for a range's `__getitem__`,
`Int` for its `__len__`,
the result of its operator, the type of the `__invert__` of the operand
for `~x` or of a struct's `__bool__` result for `not x`, or, for $`\mathsf{and}` and $`\mathsf{or}`
on operands whose forms give the same struct type, $`\mathsf{Int}`,
String or list type, that type, where a quoted literal counts as a String, an array of its first element's type for a
literal with no type expected each of whose elements' forms gives that
type, a quoted literal again counting as a String (one whose element's form gives none, or another type, is left to
checking), a list or an array literal's type, an $`\mathsf{Int}` for $`[e]` of type $`\mathsf{Int}`, and
$`\mathsf{List}[u]` for $`\mathsf{List}[u](\ldots)`. A call of a name
that a variable hides, and any other form, gives none, and so does a
lookup that fails. The operand itself then reports the error.
Bounds of a range, iterator arguments and String positions also use
the result type of a call through a function value, or `None` for
a call of the prelude `print`. For example, when `f` stores a function
that gives an `Int`, the index in `s[f(s)]` is an integer.
:::

```pins
MojoGrimoire.Check.calledResult? 15551337101603130689

MojoGrimoire.Check.operandTy 16312601850160117877

MojoGrimoire.Check.operandTy.formTy 18196407808375019405

MojoGrimoire.Check.operandTy.argumentTy 6468481563433194214

MojoGrimoire.Check.operandTy.rangeElem 7685493223549626257

MojoGrimoire.Check.operandTy.sameTy 11967722728041846340

MojoGrimoire.Check.operandTy.formTys 10249290860915122141

MojoGrimoire.Check.declaredResult 5992515401720121925

MojoGrimoire.Check.iterationResult 12211267176712237581

MojoGrimoire.Check.rangeMethod 15859336576579010222

MojoGrimoire.Check.rangeMethodBuilder 11554001467787138864
```
