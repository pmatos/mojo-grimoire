import VersoManual
import MojoGrimoire.Interp.String
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "String operations" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Interp.Arg.read MojoGrimoire.Interp.Arg.text
A borrowed argument gives the current contents of its place. A
temporary gives its stored value. A String argument supplies the
text of that value.
:::

:::readable MojoGrimoire.Interp.countIn MojoGrimoire.Interp.stringCount MojoGrimoire.Interp.caseFixed MojoGrimoire.Interp.stringIsCase MojoGrimoire.Interp.stringRepeat MojoGrimoire.Interp.stringJustify
`count` counts the non-overlapping occurrences of its text from the
left, and the empty text once more than the receiver has bytes.
`isupper` holds when no character changes on uppercasing and at least
one changes on lowercasing, and `islower` swaps the two cases: a
character that neither mapping changes is ignored, and a titlecase
letter such as `ǅ` fails both. A repetition with a count below one is
empty. A padding method returns text at least as wide as its width, in
bytes, as it is. Otherwise it adds the first character of the fill,
on the left for `ascii_rjust`, on the right for `ascii_ljust`, and for
`ascii_center` the smaller half on the left. An empty fill then fails
as an index out of bounds.
:::
:::readable MojoGrimoire.Interp.stringValue (pin := MojoGrimoire.Core.stringUpper) (pin := MojoGrimoire.Core.stringLower) (pin := MojoGrimoire.Core.stringAffixMatches) (pin := MojoGrimoire.Core.intOfString)
A copy has the same text. `upper` and `lower` give the Unicode case
conversions of the text. `byte_length` counts UTF-8 bytes. The empty
String is false and any other String is true. An integer conversion
returns the signed decimal value or raises the corresponding conversion
error.

Addition concatenates the texts in order. An append replaces its
receiver with the concatenation after both operands have been read.
Comparisons use lexicographic order. A prefix or suffix test compares
an affix of the selected byte interval. `count_codepoints` counts scalar
values, and `is_ascii_digit` holds for nonempty text of ASCII digits.
:::

:::readable MojoGrimoire.Interp.stringResult
Evaluate the arguments from left to right, then read the borrowed
places. A temporary receiver remains alive through the operation. On
return, release the call's temporaries, including when integer conversion
raises an error.
:::

```pins
MojoGrimoire.Interp.Arg.read 13076083194735050271

MojoGrimoire.Interp.Arg.text 17651921307481749088

MojoGrimoire.Interp.stringValue 15239968263281091394

MojoGrimoire.Core.stringUpper 12708157678191708262

MojoGrimoire.Core.stringLower 1524135086659761234

MojoGrimoire.Core.stringAffixMatches 3069569755890227316

MojoGrimoire.Core.intOfString 12552796595614973222

MojoGrimoire.Interp.stringResult 651675014669443278

MojoGrimoire.Interp.countIn 5683089292279212206

MojoGrimoire.Interp.stringCount 567930059196395281

MojoGrimoire.Interp.caseFixed 12348998371929398138

MojoGrimoire.Interp.stringIsCase 12295800407908393327

MojoGrimoire.Interp.stringRepeat 13273726606581333038

MojoGrimoire.Interp.stringJustify 4214263515061138177
```
