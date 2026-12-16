import VersoManual
import MojoGrimoire.Core.FloatOperands
import MojoGrimoire.Core.FloatPower
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Choosing floating-point operands" =>

:::moduleDocs
:::

An operation chooses the types of its operands before it produces a
result. An annotation on the result cannot change that choice.

:::readable MojoGrimoire.Core.FloatOperand MojoGrimoire.Core.FloatOperands (pin := MojoGrimoire.Core.FloatFormat) (pin := MojoGrimoire.Core.SpecialFloatFormat) (pin := MojoGrimoire.Core.IntOperand) (pin := MojoGrimoire.Core.IntOperands)
An operand can be an exact literal or a scalar with a fixed type.
An expression such as `1 + 2` is still an integer literal, just as
`1.0 + 2.0` is still a floating-point literal. An explicit conversion
such as `Float32(3)` gives a scalar.

An operation may keep the two values exact, choose one floating-point
format, or take an integer exponent of its own type. Two integer
operands use the integer rules except for `/` on two literals.
Some pairs have no compatible operand types.
:::

:::readable MojoGrimoire.Core.FloatOperand.fitsFloat MojoGrimoire.Core.FloatOperand.comparison (pin := MojoGrimoire.Core.IntOperand.common) (pin := MojoGrimoire.Core.FloatCmp.eval) (pin := MojoGrimoire.Core.FloatCmp.evalStored?) (pin := MojoGrimoire.Core.FloatCmp.evalSpecial?) (pin := MojoGrimoire.Core.ScalarFloat.ofLiteral) (pin := MojoGrimoire.Core.ScalarFloat.ofIntLiteral) (pin := MojoGrimoire.Core.FloatNumber.literalPlus)
All six comparisons use the same conversions. A floating-point literal
can be compared exactly with a floating-point or integer literal on its
right. Order matters. `3.0 == 3` holds, but `3 == 3.0` is ill-typed.
Unary plus gives `+3.0` type `Float64`, so `3 == +3.0` holds.

A floating-point scalar fixes the target format. An integer or
floating-point literal on either side takes that format. For
example, `Float16(2048) == 2049` and
`2049.0 == Float16(2048)` both hold. The tie at $`2049`
rounds to the even significand at $`2048`. Two floating-point
scalars must have the same format. An integer scalar cannot be compared
directly with a floating-point scalar or literal.
:::

:::readable MojoGrimoire.Core.FloatOp.operands (pin := MojoGrimoire.Core.FloatOperand.comparison) (pin := MojoGrimoire.Core.FloatOp.evalLiteral) (pin := MojoGrimoire.Core.FloatOp.evalStored?) (pin := MojoGrimoire.Core.SpecialFloat.mul?)
With an ordinary floating-point scalar, arithmetic uses the same
conversions as comparisons. The result has the scalar's type.

With two literals, floor division `//` and remainder `%` also follow
the comparison rule. The operators `+`, `-`, `*` and `/` additionally
accept an integer literal on the left and a floating-point literal on
the right. True division of two integer literals produces a floating-point
literal, so `3 / 2` is exactly $`3/2`. When either integer operand is
a scalar, `/` on two integers takes their common integer type.

For example, `0.1 + 0.2 == 0.3` holds exactly. Store both inputs in
`Float64` first and their rounded sum is greater than the rounded
`0.3`. With a `Float32` scalar `x`, both `x + 0.5` and `1 + x` give
`Float32` results. Assigning either directly to a `Float64` variable
is ill-typed.

The four-bit and exponent-only formats have products and comparisons
of matching scalars. They have no sum, difference, quotient or
remainder. Selecting a conversion target for a literal alone does
not establish that an operation is available.
:::

:::readable MojoGrimoire.Core.FloatOperand.power MojoGrimoire.Core.FloatOperand.power.floating (pin := MojoGrimoire.Core.IntOp.operands) (pin := MojoGrimoire.Core.FloatOperand.fitsFloat) (pin := MojoGrimoire.Core.FloatFormat.width) (pin := MojoGrimoire.Core.ScalarFloat.ofLiteral) (pin := MojoGrimoire.Core.ScalarInt.ofInt) (pin := MojoGrimoire.Core.ScalarInt.toInt) (pin := MojoGrimoire.Core.ScalarFloat.powInt) (pin := MojoGrimoire.Core.ScalarFloat.powFloat?)
A floating-point literal base of `**` takes type `Float64`, even when
the exponent is a literal. For example, `0.1 ** 2` has type `Float64`
and compares unequal to `0.01`. An ordinary floating-point scalar base
retains its format. The result has the base's type.

An integer literal exponent takes type `Int`. An integer scalar
exponent keeps its width and signedness. A floating-point exponent
requires the same format as the floating-point base and at least
16 bits. A floating-point literal exponent rounds to that format.
Hence `Float16(-1) ** 2049` gives $`-1` while
`Float16(-1) ** 2049.0` gives $`1`. The latter exponent rounds to the
even number $`2048`. An integer base cannot take a floating-point
exponent.
:::

```pins
MojoGrimoire.Core.FloatOperand 6217190000917207740

MojoGrimoire.Core.FloatOperands 11701217042348693646

MojoGrimoire.Core.FloatFormat 15043011624541207463

MojoGrimoire.Core.SpecialFloatFormat 9403051498785229846

MojoGrimoire.Core.IntOperand 5194021062679651596

MojoGrimoire.Core.IntOperands 3057490238260841699

MojoGrimoire.Core.FloatOperand.fitsFloat 15676743851993958989

MojoGrimoire.Core.FloatOperand.comparison 1812812795561983074

MojoGrimoire.Core.IntOperand.common 6835236428685412882

MojoGrimoire.Core.FloatCmp.eval 13733097957179511909

MojoGrimoire.Core.FloatCmp.evalStored? 5036743865273760518

MojoGrimoire.Core.FloatCmp.evalSpecial? 8586731336536125092

MojoGrimoire.Core.ScalarFloat.ofLiteral 2548935063313467760

MojoGrimoire.Core.ScalarFloat.ofIntLiteral 12938653265497734222

MojoGrimoire.Core.FloatNumber.literalPlus 16673529543300810130

MojoGrimoire.Core.FloatOp.operands 11166184105211657717

MojoGrimoire.Core.FloatOp.evalLiteral 4908392795877858380

MojoGrimoire.Core.FloatOp.evalStored? 6681467819249665240

MojoGrimoire.Core.SpecialFloat.mul? 4769565728607171943

MojoGrimoire.Core.FloatOperand.power 1938771065602024046

MojoGrimoire.Core.FloatOperand.power.floating 5918284375533403487

MojoGrimoire.Core.IntOp.operands 15544398948639178502

MojoGrimoire.Core.FloatFormat.width 16526526262152846207

MojoGrimoire.Core.ScalarInt.ofInt 3646812168337981020

MojoGrimoire.Core.ScalarInt.toInt 93398371874646702

MojoGrimoire.Core.ScalarFloat.powInt 4761236502066396808

MojoGrimoire.Core.ScalarFloat.powFloat? 13710591464757365532
```
