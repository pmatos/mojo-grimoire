import VersoManual
import MojoGrimoire.Core.ForeignFormat
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Formats of C: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.FormatCount MojoGrimoire.Core.Directive MojoGrimoire.Core.DirectivePiece MojoGrimoire.Core.countOf MojoGrimoire.Core.sizeOf MojoGrimoire.Core.directiveOf MojoGrimoire.Core.directivePieces
*Definition: a format.* The format of `printf` is a text for C. Each `%` in it
starts a directive, which writes one argument, and all else is written as it
is. `%%` writes one `%`. A directive has these parts, and only the last must be
there:

- flags: `-`, `+`, a space, `#` and `0`, in any order;
- a width, a number or `*`;
- a precision after a point, a number or `*`;
- a size: `hh` for 8 bits of an integer, `h` for 16, and `l`, `ll`, `z`, `j` or
  `t` for 64. With no size 32 bits count;
- a letter, which says how the argument is written.

A `*` takes the width or the precision from an argument of its own, which
comes before the one that is written.
:::

:::readable MojoGrimoire.Core.asciiBytes MojoGrimoire.Core.Directive.fill MojoGrimoire.Core.Directive.sign
*Definition: the field of a directive.* What a directive writes fills at least
its width. The spaces stand before it, or after it with the flag `-`. With the
flag `0` a number gets zeros instead, between its sign and its digits. A number
that is not negative gets the sign `+` or a space when a flag asks for it.
:::

:::readable MojoGrimoire.Core.Directive.whole
*Definition: integers.* `%d` and `%i` write a signed number to the base 10. `%u`
writes one with no sign to the base 10, `%o` to the base 8 and `%x` and `%X` to
the base 16. Only as many low bits of the argument count as the size says. The
precision is the least number of digits, which is 1 when none is given, so 0
with the precision 0 writes nothing. With the flag `#` a number to the base 16
that is not 0 starts with `0x`, and one to the base 8 with the digit 0. A
precision takes away the effect of the flag `0`.
:::

:::readable MojoGrimoire.Core.decimalPlacesOf MojoGrimoire.Core.pointed MojoGrimoire.Core.decimalExponent MojoGrimoire.Core.scientific MojoGrimoire.Core.scientificText MojoGrimoire.Core.magnitudeText
*Definition: the digits of a floating-point number.* The exact value of the
number is rounded once, to the even digit from the middle.

- `%f` writes as many digits after the point as the precision says.
- `%e` writes one digit before the point and an exponent of at least two digits.
- `%g` writes as many digits in all as the precision says, at least one. It
  writes like `%e` when the exponent is below -4 or not below the precision, and
  else like `%f`. It leaves out the zeros at the end of the fraction, unless the
  flag `#` is there.

With no precision it is 6.
:::

:::readable MojoGrimoire.Core.Directive.float MojoGrimoire.Core.Directive.bytes
*Definition: what a directive writes.* A capital letter writes capital
letters. An infinity is written `inf`, and what is no number `nan` or `-nan`, and
the flag `0` does not fill them with zeros. `%s` and `%c` write bytes as they
are.
:::

```pins
MojoGrimoire.Core.FormatCount 3036384377063064961

MojoGrimoire.Core.Directive 5915804810247726120

MojoGrimoire.Core.DirectivePiece 1571674874711747554

MojoGrimoire.Core.countOf 10014391987203289553

MojoGrimoire.Core.sizeOf 9399372617705646893

MojoGrimoire.Core.directiveOf 17863000074496405727

MojoGrimoire.Core.directivePieces 13435636234173350554

MojoGrimoire.Core.asciiBytes 11677683817598744817

MojoGrimoire.Core.Directive.fill 16962930644600547851

MojoGrimoire.Core.Directive.sign 6754154379626076990

MojoGrimoire.Core.Directive.whole 16536308808021552727

MojoGrimoire.Core.decimalPlacesOf 11992440971647715202

MojoGrimoire.Core.pointed 13653384988257585553

MojoGrimoire.Core.decimalExponent 10026407758103348733

MojoGrimoire.Core.scientific 5618821977588707454

MojoGrimoire.Core.scientificText 867998222824766717

MojoGrimoire.Core.magnitudeText 11695825628630247785

MojoGrimoire.Core.Directive.float 18027978127269426195

MojoGrimoire.Core.Directive.bytes 11040031929176307911
```
