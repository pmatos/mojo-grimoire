import VersoManual
import MojoGrimoire.Parse.Decimal
import MojoGrimoire.Parse.Lexer
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section on decimal floating-point literals.
The extra pins cover the boundary with an integer part.
-/

#doc (Manual) "Decimal floating-point literals" =>

:::moduleDocs
:::

A decimal floating-point literal has a decimal point, an exponent or
both. Its magnitude is exact before conversion to a floating-point type.
A sign before the magnitude is a separate operator, as in `-.5`.

:::readable MojoGrimoire.Parse.Decimal
*Decimal magnitude.* A natural coefficient $`c` and an integer exponent
$`p` denote $`c \times 10^p`. For example, `1.5` gives $`15 \times 10^{-1}`,
`1.005` gives $`1005 \times 10^{-3}` and `1.0050` gives
$`10050 \times 10^{-4}`.
:::

:::readable MojoGrimoire.Parse.decimalDigits
*Digits and separators.* Each fractional or exponent digit $`d`
changes the accumulated value $`v` to $`10v+d`. After the first digit
of either part, underscores may repeat or end that part. Only digits
count towards the number of places.
For example, the fraction in `1.0__05_0` has four places.
:::

:::readable MojoGrimoire.Parse.scanDecimal (pin := MojoGrimoire.Parse.scanInteger) (pin := MojoGrimoire.Parse.scanInteger.digits) (pin := MojoGrimoire.Parse.decimalDigits)
*The extent of the literal.* The whole part follows the decimal integer
rules. A binary, octal or hexadecimal prefix cannot start a decimal
floating-point literal. After the whole part, an adjacent dot belongs
to the number even without a fraction. Without a whole part, the dot
must be followed by a digit. Thus `2.` and `.5` are both complete
spellings. In `2.copy()` the number ends after the dot and `copy` is a
new name. In `2..copy()` the second dot introduces the member.

An attached `e` or `E` introduces the exponent. One `+` or `-` may
stand between the marker and the first digit. A missing digit, as in
`1e_2` or `.5e-`, is a syntax error on that line. After the exponent digits,
a second marker starts a new name. With neither point nor exponent,
a whole part stays an integer.

Append the fractional digits to the whole part, taking zero for a
missing whole part. This gives the coefficient. Subtract the number
of fractional places from the written exponent, taking zero for a
missing exponent. For example, `1_2.0_05_0e-0_1` denotes
$`120050 \times 10^{-5}`.
:::

:::readable MojoGrimoire.Parse.Decimal.value? MojoGrimoire.Parse.decimalPlaces
*The value of the literal.* The literal denotes the rational number
$`c \times 10^p`, with no rounding. An exponent $`p` further from zero than
$`2^{17}` is outside the subset, unless the coefficient is zero.
:::

```pins
MojoGrimoire.Parse.Decimal 1207450877499144141

MojoGrimoire.Parse.decimalDigits 16300262562174493375

MojoGrimoire.Parse.scanDecimal 15819445901222245666

MojoGrimoire.Parse.scanInteger 4218337612603324533

MojoGrimoire.Parse.scanInteger.digits 16934832455847984691

MojoGrimoire.Parse.Decimal.value? 9127891388204866022

MojoGrimoire.Parse.decimalPlaces 3313043285395864060
```
