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

:::readable MojoGrimoire.Core.ScalarInt.order? (pin := MojoGrimoire.Core.ScalarInt.toInt)
The six comparisons `<`, `<=`, `>`, `>=`, `==` and `!=` require
the same type on both sides. They compare the mathematical values.
Thus `Int8(-1) < Int8(1)` holds and `UInt8(-1) < UInt8(1)` does not.
:::

:::readable MojoGrimoire.Core.IntOp MojoGrimoire.Core.IntOp.accepts
On scalar integers, the result has the left operand's type.
Both operands must have the same type, except that the exponent
of `**` can have any scalar integer type.
:::

:::readable MojoGrimoire.Core.IntOpError MojoGrimoire.Core.intRemainder MojoGrimoire.Core.IntOp.eval (pin := MojoGrimoire.Core.ScalarInt.ofInt) (pin := MojoGrimoire.Core.ScalarInt.toInt)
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
  an unsigned type. The count $`n` must satisfy $`0 \leq n < w`.
  A shift falls outside the subset exactly when it is evaluated with
  a count outside this range.
:::

:::readable MojoGrimoire.Core.IntLiteralResult MojoGrimoire.Core.IntOp.evalLiteral (pin := MojoGrimoire.Core.intRemainder) (pin := MojoGrimoire.Core.ScalarInt.ofInt) (pin := MojoGrimoire.Core.IntKind.width)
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
on conversion, even though `(1 << 64) == 0` is false. If the magnitude
of an exact result needs more bits than the available fuel allows,
evaluation stops with `outOfFuel`. Zero needs no bits.
:::

```pins
MojoGrimoire.Core.ScalarInt.neg 11403756293473521965

MojoGrimoire.Core.ScalarInt.invert 1396894754749776148

MojoGrimoire.Core.ScalarInt.order? 8290349852932052836

MojoGrimoire.Core.ScalarInt.toInt 93398371874646702

MojoGrimoire.Core.IntOp 6573588118112608807

MojoGrimoire.Core.IntOp.accepts 17723599732586213898

MojoGrimoire.Core.IntOpError 5682650583947090938

MojoGrimoire.Core.intRemainder 13664774831914587369

MojoGrimoire.Core.IntOp.eval 16810822122463287309

MojoGrimoire.Core.ScalarInt.ofInt 3646812168337981020

MojoGrimoire.Core.IntLiteralResult 4237126303961041213

MojoGrimoire.Core.IntOp.evalLiteral 717562784648535468

MojoGrimoire.Core.IntKind.width 10332485980480767677
```
