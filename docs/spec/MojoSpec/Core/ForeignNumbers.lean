import VersoManual
import MojoGrimoire.Core.ForeignNumbers
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Numbers that C functions compute: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.digitOf MojoGrimoire.Core.isBlank MojoGrimoire.Core.digitsOf MojoGrimoire.Core.signOf MojoGrimoire.Core.readWhole MojoGrimoire.Core.NumberRead MojoGrimoire.Core.rangeError MojoGrimoire.Core.argumentError MojoGrimoire.Core.readUnsigned MojoGrimoire.Core.readSigned
*Definition: a number from a text for C.* `strtoull` skips blanks, reads a sign
if there is one, and then as many digits of its base as follow. Letters are
digits from 10 on. In the base 16, `0x` may stand before a digit. The base 0
takes the base from the text: 16 after `0x`, 8 after `0`, and else 10. With a
minus sign the result is the negative number modulo 2^64. A number of 2^64 or
more gives the highest number that there is. Where the digits end is a result
too, and it is the start of the text when there are none. A base that is none
gives 0, and no end. `strtoll` reads a signed number in the same way, and one that
is out of range gives the nearest that there is. A number out of range is the
error 34, and a base that is none the error 22.
:::

:::readable MojoGrimoire.Core.lowerByte MojoGrimoire.Core.pointDigits MojoGrimoire.Core.exponentOf MojoGrimoire.Core.scaledFloat MojoGrimoire.Core.readFloat
*Definition: a floating-point number from a text for C.* `strtod` reads digits
with at most one point, and an exponent of ten after `e`. After `0x` it reads
digits to the base 16, and an exponent of two after `p`. It also reads `inf`,
`infinity` and `nan`, in small or capital letters. The number is rounded once. One
that is too large gives an infinity. That is the error 34, and so is one below
the smallest normal number that is not exact.
:::

:::readable MojoGrimoire.Core.ofDigits MojoGrimoire.Core.lowDigits MojoGrimoire.Core.digitCount
*Definition: digits of a base.* A number is the sum of its digits, each times a
power of the base. The number 0 has no digits.
:::

:::readable MojoGrimoire.Core.WordOrder MojoGrimoire.Core.WordOrder.bits MojoGrimoire.Core.WordOrder.of? MojoGrimoire.Core.pieces MojoGrimoire.Core.importNumber MojoGrimoire.Core.exportNumber
*Definition: a number as words in memory.* GMP reads a number from words and
writes it to words. The caller says how many bytes a word has, whether the first
word is the highest one, whether the first byte of a word is the highest one,
and how many of the upper bits of a word stay unused. A number that is
written has no words above its highest digit, so 0 has none.
:::

:::readable MojoGrimoire.Core.sizeInBase? MojoGrimoire.Core.gmpResult?
*Definition: arithmetic of GMP.* A product, a power and a greatest common
divisor are those of whole numbers. A quotient is rounded towards zero, and the
remainder has the sign of the number that is divided. A division by 0 has no
result. GMP finds how many digits of the base 10 a number has from how many bits
it has, so its answer is one too high for some numbers.
:::

```pins
MojoGrimoire.Core.digitOf 1827427458903715817

MojoGrimoire.Core.isBlank 4768216050015930369

MojoGrimoire.Core.digitsOf 5912045687204106304

MojoGrimoire.Core.signOf 8426607942269232412

MojoGrimoire.Core.readWhole 11255507458165682847

MojoGrimoire.Core.NumberRead 8928000814039247009

MojoGrimoire.Core.rangeError 7204265353896759373

MojoGrimoire.Core.argumentError 7428773672025376669

MojoGrimoire.Core.readUnsigned 2144320794730067131

MojoGrimoire.Core.readSigned 14034092148215965943

MojoGrimoire.Core.lowerByte 14044746426557512961

MojoGrimoire.Core.pointDigits 8215414880411379609

MojoGrimoire.Core.exponentOf 14288225245275435740

MojoGrimoire.Core.scaledFloat 17156624065891451903

MojoGrimoire.Core.readFloat 4692966787112976480

MojoGrimoire.Core.ofDigits 3635128871410682478

MojoGrimoire.Core.lowDigits 2978398464922311188

MojoGrimoire.Core.digitCount 5323654712619011623

MojoGrimoire.Core.WordOrder 15488041447745766795

MojoGrimoire.Core.WordOrder.bits 9036170557559215422

MojoGrimoire.Core.WordOrder.of? 10828369741427947418

MojoGrimoire.Core.pieces 14463076421220458864

MojoGrimoire.Core.importNumber 5332015552904627046

MojoGrimoire.Core.exportNumber 11338219953788667899

MojoGrimoire.Core.sizeInBase? 15805997981792756271

MojoGrimoire.Core.gmpResult? 6826954462068759668
```
