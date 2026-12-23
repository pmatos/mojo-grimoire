import VersoManual
import MojoGrimoire.Core.FloatPowerExp
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Exponentials for powers" =>

:::moduleDocs
:::

The exponential in a power uses a short polynomial on a small
interval. A power of two then restores the scale.

:::readable MojoGrimoire.Core.FloatPower.clampExp (pin := MojoGrimoire.Core.FloatPower.rounded) (pin := MojoGrimoire.Core.FloatCmp.eval)
Limit the argument to the appropriate interval. Round the endpoints
to the working precision first. Positive infinity and NaN select the
upper endpoint. Negative infinity selects the lower endpoint.

* `Float64` uses `-709.436139303` through `709.437`.
* `Float32` uses `-88.3762626647949` through `88.3762626647950`.
:::

:::readable MojoGrimoire.Core.FloatPower.expCoefficients MojoGrimoire.Core.FloatPower.expSingleTerms MojoGrimoire.Core.FloatPower.expDoubleTerms MojoGrimoire.Core.FloatPower.expTaylor (pin := MojoGrimoire.Core.FloatPower.coefficients) (pin := MojoGrimoire.Core.FloatPower.polynomial)
At the reduced argument $`z` evaluate the Taylor polynomial
$`\sum_{j=0}^d z^j/j!`. The degree $`d` is thirteen at double
precision and seven at single precision. Round each reciprocal
factorial before use. This gives fourteen coefficients at double
precision or eight at single precision. Start with the highest
coefficient and use one fused multiply-add for each successive
coefficient.
:::

:::readable MojoGrimoire.Core.FloatPower.expScale (pin := MojoGrimoire.Core.FloatFormat.bias) (pin := MojoGrimoire.Core.FloatFormat.hiddenBit) (pin := MojoGrimoire.Core.ScalarFloat.value)
To form the scale for an integer $`k`, use a positive sign, a zero
fraction and an exponent field of $`k` plus the bias. An ordinary
exponent field gives $`2^k`. A field of all zeros gives zero. All
ones give positive infinity.
:::

:::readable MojoGrimoire.Core.FloatPower.expWide (pin := MojoGrimoire.Core.FloatPower.working) (pin := MojoGrimoire.Core.FloatPower.clampExp) (pin := MojoGrimoire.Core.FloatPower.fused) (pin := MojoGrimoire.Core.FloatPower.logTwoHigh) (pin := MojoGrimoire.Core.FloatPower.logTwoLow) (pin := MojoGrimoire.Core.FloatPower.expTaylor) (pin := MojoGrimoire.Core.FloatPower.expScale) (pin := MojoGrimoire.Core.FloatNumber.floor)
Use `Float64` for a `Float64` argument and `Float32` for a narrower
argument. For the limited argument $`a`, compute
$`k=\lfloor a\log_2(e)+1/2\rfloor` with the rounded constant and a
fused multiply-add. The limited argument keeps $`k` between
$`-1023` and $`1024` at double precision and between $`-127` and
$`128` at single precision, inclusive.
Subtract $`kH` from $`a` with a fused operation,
where $`H` is the leading part of the logarithm of two. At double
precision also subtract $`kL`, using the low part and another fused
operation. The result is the reduced argument.

Multiply the Taylor polynomial by the scale, rounding to working
precision. Take the larger of this product and $`a`. Near the lower
end of the interval the scale can turn to zero before the exact
exponential would round to zero. At single precision, for example,
the exponential calculation gives a subnormal at `-87.66015625`
and zero at `-87.73828125`.
:::

```pins
MojoGrimoire.Core.FloatPower.clampExp 14348744904663297725

MojoGrimoire.Core.FloatPower.rounded 11530749558347445859

MojoGrimoire.Core.FloatCmp.eval 15273233520112403010

MojoGrimoire.Core.FloatPower.expCoefficients 2193550604454902582

MojoGrimoire.Core.FloatPower.expSingleTerms 7214170412980467445

MojoGrimoire.Core.FloatPower.expDoubleTerms 4857647305093855115

MojoGrimoire.Core.FloatPower.expTaylor 6556280987953426841

MojoGrimoire.Core.FloatPower.coefficients 4268198080249786213

MojoGrimoire.Core.FloatPower.polynomial 7687825571255947209

MojoGrimoire.Core.FloatPower.expScale 11587885183087939770

MojoGrimoire.Core.FloatFormat.bias 6762959250242839378

MojoGrimoire.Core.FloatFormat.hiddenBit 585086003353238072

MojoGrimoire.Core.ScalarFloat.value 18372156414811768926

MojoGrimoire.Core.FloatPower.expWide 5338750887424523519

MojoGrimoire.Core.FloatPower.working 17281508347234868158

MojoGrimoire.Core.FloatPower.fused 10165746925892842076

MojoGrimoire.Core.FloatPower.logTwoHigh 3438132901248350429

MojoGrimoire.Core.FloatPower.logTwoLow 16238268866801184971

MojoGrimoire.Core.FloatNumber.floor 4667412861529815935
```
