import VersoManual
import MojoGrimoire.Check.OperatorNames
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The methods of operators" =>

:::moduleDocs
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

:::readable MojoGrimoire.Check.compares MojoGrimoire.Check.computes
*Definition: comparisons and computations.* $`<`, $`\le`, $`>`, $`\ge`, $`==`
and $`!=` compare. Every other binary operator but $`\mathsf{and}` and
$`\mathsf{or}` computes.
:::

:::readable MojoGrimoire.Check.hasOperator
*Rule: the operators that a number type has.*

- An integer type has every operator, with an exponent of an integer type.
- The boolean scalar has `&`, `|` and `^` alone.
- A floating-point type has `+`, `-`, `*`, `/`, `//`, `%` and `**`. The
  exponent has any integer type, or, for a type of at least 16 bits, the
  type of the base.
- The special floating-point types have `*` alone.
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

```pins

MojoGrimoire.Check.binaryMethod 16443175092940113756

MojoGrimoire.Check.reflectedMethod 8884927738281348656

MojoGrimoire.Check.unaryMethod 13625269259197235382

MojoGrimoire.Check.compares 11754630122435171420

MojoGrimoire.Check.computes 2239215230512336301

MojoGrimoire.Check.hasOperator 7213670943785101918

MojoGrimoire.Check.hasConversion 16830955731473361618

MojoGrimoire.Check.unaryConstraint 1104090237189391988
```
