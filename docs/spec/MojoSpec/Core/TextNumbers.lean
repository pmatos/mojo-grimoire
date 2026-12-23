import VersoManual
import MojoGrimoire.Core.TextNumbers
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Numbers read from text" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.asciiSpace
*Definition: spacing characters.* They are the space `U+0020`, the controls
`U+0009` through `U+000D`, and the separators `U+001C` through `U+001E`. A
nonbreaking space is none of them, and neither is `U+001F`.
:::

:::readable MojoGrimoire.Core.digitValue? MojoGrimoire.Core.prefixBase? MojoGrimoire.Core.readDigits MojoGrimoire.Core.integerOfText
*Rule: an integer read from text.* `atol(t, b)` reads the text $`t` in the base
$`b`, and `Int(t)` is `atol(t, 10)`. The base is a number from 2 to 36, or 0.
Any other raises `Base must be >= 2 and <= 36, or 0.`

The text holds, between spacing characters, an optional `+` or `-` and then
one or more digits. The letters `a` to `z`, in either case, are the digits
from 10 to 35, and every digit is below the base. A single underscore may
stand between two digits. Leading zeros are allowed. For example, the text
`" -00_42 "` gives $`-42`.

A prefix may stand before the digits: `0x` for the base 16, `0o` for 8 and `0b`
for 2, in either case, each only where it fits the base. One underscore may
follow it. In the base 0 the prefix chooses the base, and a number without one
is decimal. Such a number starts with `0` only when nothing but zeros and
underscores follows in the text. So `"00"` is 0, while `"01"` and `"0 "`
are errors.

Read from left to right. The first error raises
`String is not convertible to integer with base b: 't'`, with the entire
original text in place of `t`. For overflow, append a space and the
sentence `String expresses an integer too large to store in Int.`

Let $`L` be $`2^{63}` after a minus sign, and $`2^{63} - 1` otherwise.
Overflow occurs as soon as the magnitude is above $`L`. It also occurs when
the magnitude is above $`\lfloor L / b \rfloor` and any character but a spacing
one follows. This test precedes checking whether that character is
valid. Thus in base 10 `"922337203685477581x"` reports overflow and
`"922337203685477581 x"` reports only an invalid spelling.
:::

:::readable MojoGrimoire.Core.leadingDigits MojoGrimoire.Core.decimalOf? MojoGrimoire.Core.floatOfText (pin := MojoGrimoire.Core.ScalarFloat.ofDecimal) (pin := MojoGrimoire.Core.textRepr)
*Rule: a `Float64` read from text.* `atof(t)` and `Float64(t)` read the same
spelling between spacing characters: an optional `+` or `-`, then digits with
at most one point among them and at least one digit, then an optional
exponent, `e` or `E` with an optional sign and digits. The result is the
closest `Float64`, and the even one of two. A number too large is infinite, and
one too small is zero with the sign of the text.

The words `inf`, `infinity` and `nan` are numbers too, in any case. One `f`, one
`F` or `Ff` at the end of a number is ignored, but `inf` allows none.

Any other text raises an error that starts with
`String is not convertible to float: ` and the representation of the text. For
the empty text and for `"."` that is all. Otherwise let $`u` be the text without
its spacing characters, its sign and the ignored letter. The message names the
first character of $`u` when that is neither a digit nor a point, or else its
last character, or else says that $`u` holds an invalid one.
:::

```pins
MojoGrimoire.Core.asciiSpace 15312375646161000688

MojoGrimoire.Core.digitValue? 11002919669863113014

MojoGrimoire.Core.prefixBase? 16882565618198140143

MojoGrimoire.Core.readDigits 1292406586876048348

MojoGrimoire.Core.integerOfText 2745064379846495840

MojoGrimoire.Core.leadingDigits 11277352969321721839

MojoGrimoire.Core.decimalOf? 4790582965975099098

MojoGrimoire.Core.floatOfText 5922401261535300332

MojoGrimoire.Core.ScalarFloat.ofDecimal 135655897137932107

MojoGrimoire.Core.textRepr 6475095310786626606
```
