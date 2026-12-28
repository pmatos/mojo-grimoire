import VersoManual
import MojoGrimoire.Check.Unary
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.Unary`
in Lean mode.
-/

#doc (Manual) "Unary operations: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.unaryOperandMisfit MojoGrimoire.Check.methodUnaryTy MojoGrimoire.Check.methodUnaryTy_of_not_invert MojoGrimoire.Check.checkedUnaryTy (pin := MojoGrimoire.Check.unaryConstraint)
*Rule: the result of a unary operator.* A method the operand's type
lacks gives `missingMethod`. This misfit can be found before checking the
operand (`unaryOperandMisfit`). Except for a cast, a literal operand is
built first, including its copies. For operators other than inversion the
result then follows `unaryTy` (`methodUnaryTy_of_not_invert`). An operand
that a number type cannot convert is `noMatchingInit` of that type, but a
struct that is `Intable` is `violatedConstraint` of a floating-point type.
A sign, an inversion or a conversion that the number type lacks
(`unaryConstraint`) comes once the operation has its type.
Inversion (`UnOp.invert`) keeps the type of a number and of a
$`\mathsf{Bool}`. On a struct, `~x` calls its
`__invert__` with `x` as the receiver. A struct's `not x` applies
inversion to its `__bool__` result instead, even under releases. A
`mut self` on this temporary gives `immutablePlace`, and a wrong number
of operands gives `arityMismatch` (`invertTy`).
:::

```pins
MojoGrimoire.Check.unaryOperandMisfit 13076370800025825385

MojoGrimoire.Check.methodUnaryTy 10629690792586770659

MojoGrimoire.Check.methodUnaryTy_of_not_invert 14577667459523151608

MojoGrimoire.Check.checkedUnaryTy 12035709233209899790

MojoGrimoire.Check.unaryConstraint 1104090237189391988
```
