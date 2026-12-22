import VersoManual
import MojoGrimoire.Core.IntegerOps
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Scalar integer operations" =>

:::moduleDocs
:::

An operation on scalar integers uses their widths once literals
have taken their operand types. An operation on two integer literals
can keep an exact result until conversion.

:::readable MojoGrimoire.Core.ScalarInt.neg MojoGrimoire.Core.ScalarInt.invert
Unary `-` negates the operand and wraps to its width, even for an
unsigned type. For example, `-UInt8(3)` gives $`253`. Unary `~`
complements each bit, so `~UInt8(3)` gives $`252`.
:::

:::readable MojoGrimoire.Core.IntOperand MojoGrimoire.Core.IntOperands MojoGrimoire.Core.IntOperand.common (pin := MojoGrimoire.Core.IntKind) (pin := MojoGrimoire.Core.IntKind.width)
An integer operand is an exact literal or a scalar of a known type.
Two literals stay exact. Where the operands need a common type, a
literal takes the type of the scalar on its left or right. Two scalars
must already have the same type. Equal widths alone do not suffice,
so `Int` and `Int64` cannot be used together here.
:::

:::readable MojoGrimoire.Core.ScalarInt.order? (pin := MojoGrimoire.Core.IntOperand.common) (pin := MojoGrimoire.Core.ScalarInt.ofInt) (pin := MojoGrimoire.Core.ScalarInt.toInt)
The six comparisons `<`, `<=`, `>`, `>=`, `==` and `!=` use the
common type rule and compare the resulting mathematical values.
For example, `261 == Int8(5)` and `Int8(5) == 261` both hold because
`261` becomes $`5`. `Int8(-1) < Int8(1)` holds and
`UInt8(-1) < UInt8(1)` does not.
:::

:::readable MojoGrimoire.Core.IntOp MojoGrimoire.Core.IntOp.operands MojoGrimoire.Core.IntOp.accepts (pin := MojoGrimoire.Core.IntOperand.common) (pin := MojoGrimoire.Core.ScalarInt.ofInt) (pin := MojoGrimoire.Core.IntOp.eval)
Binary integer operations use the common type rule except for `**`.
In a power, two literals stay exact, two scalars each keep their own
type, and a literal paired with a scalar becomes an `Int` on either
side. The result of a scalar operation has the left operand's type.

For example, with `n` of type `Int8` and value $`7`, `2 ** n` gives
$`128` of type `Int`. Both `1 << n` and `255 >> n` have type `Int8`.
The first gives $`-128`. In the second, `255` becomes $`-1`, so the
result is $`-1`.
:::

:::readable MojoGrimoire.Core.IntOpError MojoGrimoire.Core.intRemainder MojoGrimoire.Core.IntOp.eval (pin := MojoGrimoire.Core.IntOp.operands) (pin := MojoGrimoire.Core.ScalarInt.ofInt) (pin := MojoGrimoire.Core.ScalarInt.toInt)
Let $`w` be the width of the left operand. Each operation wraps its
result modulo $`2^w`.

* `+`, `-` and `*` give the sum, difference and product.
* `//` rounds the quotient down. The remainder `%` is zero or has
  the sign of the divisor, so `-7 // 3` gives $`-3` and `-7 % 3`
  gives $`2`. Both operations give zero for a zero divisor. For
  constant operands consisting of the least signed value and $`-1`,
  the wrapped quotient is the least value and the remainder is zero.
* `**` raises the base to the exponent. The zeroth power of any
  value, including zero, is one. A negative exponent stops evaluation
  with an error.
* `&`, `|` and `^` take the conjunction, disjunction and exclusive
  disjunction of each corresponding pair of bits.
* `<<` moves bits left, filling with zeros. `>>` moves bits right,
  filling with copies of the sign bit for a signed type and zeros for
  an unsigned type. After conversion, the count $`n` must satisfy
  $`0 \leq n < w`. For example, `Int8(5) << 257` shifts by one place
  and gives $`10`. A shift falls outside the subset exactly when it is
  evaluated with a count outside this range.
:::

:::readable MojoGrimoire.Core.IntLiteralResult MojoGrimoire.Core.literalBits MojoGrimoire.Core.IntOp.evalLiteral (pin := MojoGrimoire.Core.intRemainder) (pin := MojoGrimoire.Core.ScalarInt.ofInt) (pin := MojoGrimoire.Core.IntKind.width)
Two integer literals have no fixed width. The sum, difference and
product are exact. Division `//` rounds down and the remainder `%`
is zero or has the divisor's sign. Both give zero for a zero divisor.
A nonnegative exponent gives the exact power, including one for
`0 ** 0`. A negative exponent requires a floating-point result.

The bitwise operations `&`, `|` and `^` use the two's complement
representations extended indefinitely with copies of the sign bit.
Left shift by $`n` multiplies by $`2^n`. Right shift divides by
$`2^n` and rounds down. Any nonnegative count is valid. For instance,
`(7 << 135) >> 133` gives $`28` and `(-37 << 80) >> 82` gives $`-10`.
Only an evaluated shift with a negative count falls outside the subset.

Conversion to `Int` keeps the low 64 bits, so `1 << 64` gives zero
on conversion, even though `(1 << 64) == 0` is false. The magnitude
of an exact result may need $`2^{16}` bits (`literalBits`). Beyond that
evaluation stops with `outOfFuel`. Zero needs no bits.
:::

```pins
MojoGrimoire.Core.ScalarInt.neg 11403756293473521965

MojoGrimoire.Core.ScalarInt.invert 1396894754749776148

MojoGrimoire.Core.IntOperand 5194021062679651596

MojoGrimoire.Core.IntOperands 3057490238260841699

MojoGrimoire.Core.IntOperand.common 6835236428685412882

MojoGrimoire.Core.IntKind 12538009696366988942

MojoGrimoire.Core.ScalarInt.order? 14928489982526088495

MojoGrimoire.Core.ScalarInt.toInt 93398371874646702

MojoGrimoire.Core.IntOp 6573588118112608807

MojoGrimoire.Core.IntOp.operands 15544398948639178502

MojoGrimoire.Core.IntOp.accepts 13959895613971767364

MojoGrimoire.Core.IntOpError 5682650583947090938

MojoGrimoire.Core.intRemainder 13664774831914587369

MojoGrimoire.Core.IntOp.eval 16810822122463287309

MojoGrimoire.Core.ScalarInt.ofInt 3646812168337981020

MojoGrimoire.Core.IntLiteralResult 4237126303961041213

MojoGrimoire.Core.IntOp.evalLiteral 717562784648535468

MojoGrimoire.Core.IntKind.width 4760916758207829325

MojoGrimoire.Core.literalBits 378937178311414127
```
