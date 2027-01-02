import VersoManual
import MojoGrimoire.Parse.BaseSource
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Base64 and Base16: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.base64EncodeSource MojoGrimoire.Parse.baseSources
*Rule: `b64encode`.* `b64encode(s)` is the text in Base64 of the bytes of $`s`, a text or a
view of bytes. Every three bytes are four letters of six bits each, of `A` to `Z`,
`a` to `z`, `0` to `9`, `+` and `/` in this order. One or two bytes at the end are
filled up with bits that are 0, and an `=` stands for each letter that no byte reaches.
`b64encode(b, r)` gives nothing and puts the text of the bytes $`b` into the `String`
$`r`, in place of what it held. Compile-time code can encode no byte: that is
`failedEvaluation`, and only the text of no bytes is a constant.
:::

:::readable MojoGrimoire.Parse.base64DecodeSource
*Rule: `b64decode`.* `b64decode(s)` gives the bytes of a text in Base64 as a
`List[UInt8]`, or raises an `Error`. It takes these steps:

- White space is left out, wherever it stands: the blank and the characters 9 to 13.
- The number of bytes that are left must be divisible by four, or it raises.
- They are read four at a time. Each of the four is a letter, which is its six
  bits, or an `=`, which is 0. It raises for the first byte that is neither, and the message
  shows the character with the number of that byte.
- The four give three bytes. With an `=` in the third place they give one, and
  with an `=` in the fourth place two, and then nothing more is read: what follows may
  be any text. An `=` in the first or the second place is only the value 0.

Bits that belong to no byte are dropped, whatever they are. So `"YQ=="`, `"YR=="` and
`"YQ==$$$$"` are all the byte 97, and `"===="` is the byte 0.
:::

:::readable MojoGrimoire.Parse.base16EncodeSource MojoGrimoire.Parse.base16DecodeSource
*Rule: `b16encode` and `b16decode`.* `b16encode(s)` is two digits for each byte of the
text $`s`, of `0` to `9` and `A` to `F`. `b16decode(s)` gives the bytes of such a text as a
`List[UInt8]`. It raises an `Error` when the number of bytes of $`s` is odd, and otherwise for the
first character that is no such digit, which a small letter or a blank is not either.
:::

```pins
MojoGrimoire.Parse.base64EncodeSource 12681497657370981758

MojoGrimoire.Parse.baseSources 9884797610263177779

MojoGrimoire.Parse.base64DecodeSource 16564000234464476088

MojoGrimoire.Parse.base16EncodeSource 7313106509575894176

MojoGrimoire.Parse.base16DecodeSource 10996542205948915802
```
