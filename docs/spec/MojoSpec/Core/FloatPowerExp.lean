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
MojoGrimoire.Core.FloatPower.clampExp 9739604823691729235

MojoGrimoire.Core.FloatPower.rounded 991789462976034651

MojoGrimoire.Core.FloatCmp.eval 13733097957179511909

MojoGrimoire.Core.FloatPower.expCoefficients 9835968980113798707

MojoGrimoire.Core.FloatPower.expSingleTerms 5161963969204411874

MojoGrimoire.Core.FloatPower.expDoubleTerms 4955724157750669230

MojoGrimoire.Core.FloatPower.expTaylor 3957372061212089035

MojoGrimoire.Core.FloatPower.coefficients 5818186718176088644

MojoGrimoire.Core.FloatPower.polynomial 8752222368943743764

MojoGrimoire.Core.FloatPower.expScale 8671319130715920374

MojoGrimoire.Core.FloatFormat.bias 6311080950722096345

MojoGrimoire.Core.FloatFormat.hiddenBit 8629194576192992050

MojoGrimoire.Core.ScalarFloat.value 17497051532536569313

MojoGrimoire.Core.FloatPower.expWide 9665612846501568758

MojoGrimoire.Core.FloatPower.working 7762737465204120347

MojoGrimoire.Core.FloatPower.fused 2438314649404995040

MojoGrimoire.Core.FloatPower.logTwoHigh 13195576626765617688

MojoGrimoire.Core.FloatPower.logTwoLow 8786871573303845854

MojoGrimoire.Core.FloatNumber.floor 17253490704078048922
```
