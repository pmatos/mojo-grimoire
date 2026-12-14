import VersoManual
import MojoGrimoire.Core.IntegerOps
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Scalar integer operations" =>

:::moduleDocs
:::

The following rules apply to values of scalar integer types once
literals have taken their operand types.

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
The binary integer operations give a result of the left operand's type.
They require the same type on both sides, except that the exponent
of `**` can have any scalar integer type.
:::

:::readable MojoGrimoire.Core.IntOpError MojoGrimoire.Core.IntOp.eval (pin := MojoGrimoire.Core.ScalarInt.ofInt) (pin := MojoGrimoire.Core.ScalarInt.toInt)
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

```pins
MojoGrimoire.Core.ScalarInt.neg 11403756293473521965

MojoGrimoire.Core.ScalarInt.invert 1396894754749776148

MojoGrimoire.Core.ScalarInt.order? 8290349852932052836

MojoGrimoire.Core.ScalarInt.toInt 93398371874646702

MojoGrimoire.Core.IntOp 6573588118112608807

MojoGrimoire.Core.IntOp.accepts 17723599732586213898

MojoGrimoire.Core.IntOpError 5682650583947090938

MojoGrimoire.Core.IntOp.eval 199977526180707966

MojoGrimoire.Core.ScalarInt.ofInt 3646812168337981020
```
