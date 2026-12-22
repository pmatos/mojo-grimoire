import VersoManual
import MojoGrimoire.Interp.String
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "String operations" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Interp.Arg.read MojoGrimoire.Interp.Arg.text MojoGrimoire.Interp.Arg.cell
A borrowed argument gives the current contents of its place. A
temporary gives its stored value. A String argument supplies the
text of that value. An append changes the place or the temporary its
first argument names (`Arg.cell`).
:::

:::readable MojoGrimoire.Interp.replaceIn MojoGrimoire.Interp.stringReplace
`replace` replaces each occurrence of its first text with its second,
from the left, without overlap: `"aaa"` with `aa` replaced by `x` is
`xa`. The empty text occurs before each character but not after the
last, so `"ab"` with the empty text replaced by `-` is `-a-b`, and
empty text stays empty.
:::

:::readable MojoGrimoire.Interp.Value.hasStruct MojoGrimoire.Interp.reprTypeName MojoGrimoire.Interp.hexByte MojoGrimoire.Interp.reprText MojoGrimoire.Interp.reprValue MojoGrimoire.Interp.reprValues MojoGrimoire.Interp.stringFormat MojoGrimoire.Interp.stringJoin (pin := MojoGrimoire.Core.formatTemplate) (pin := MojoGrimoire.Interp.Value.show)
*Joining and formatting.* `sep.join(xs)` writes the elements of `xs`
as `print` writes them, with `sep` between them: `",".join([1, 2])` is
`1,2`. `t.format(a, b, …)` writes the pieces of its template `t` in
order, each field as `print` writes its argument, or as its
representation with `!r`. A representation writes text in single
quotes, escaping a quote, a backslash and the ASCII control characters
(`'it\'s'`, `'\x01'`), a number with its type, as `Int(1)` or `Float32(0.5)`, a `Bool` as `True` or
`False`, and a list or an array with its type and the representations
of its elements, as `List[SIMD[DType.int, 1]]([Int(1), Int(2)])`. A
template error is raised with its message. A struct written by `join`
or `format`, by its own writer or as its representation, is outside the
subset for now.
:::

:::readable MojoGrimoire.Interp.countIn MojoGrimoire.Interp.stringCount MojoGrimoire.Interp.stringIsCase MojoGrimoire.Interp.stringRepeat MojoGrimoire.Interp.stringJustify
`count` counts the non-overlapping occurrences of its text from the
left, and the empty text once more than the receiver has bytes.
`isupper` holds when no character changes on uppercasing and at least
one changes on lowercasing, and `islower` swaps the two cases: a
character that neither mapping changes is ignored, and a titlecase
letter such as `ǅ` fails both. A repetition with a count below one is
empty, as is any repetition of empty text. A padding method returns text at least as wide as its width, in
bytes, as it is. Otherwise it adds the first character of the fill,
on the left for `ascii_rjust`, on the right for `ascii_ljust`, and for
`ascii_center` the smaller half on the left. An empty fill then fails
as an index out of bounds, and a fill whose first character is not
ASCII is outside the subset, since it pads with one byte of that
character. A repetition or padding of more bytes than the fuel left
stops the run, as a list's `resize` does.
:::
:::readable MojoGrimoire.Interp.stringValue (pin := MojoGrimoire.Core.stringUpper) (pin := MojoGrimoire.Core.stringLower) (pin := MojoGrimoire.Core.stringAffixMatches) (pin := MojoGrimoire.Core.intOfString)
A copy has the same text. `upper` and `lower` give the Unicode case
conversions of the text. `byte_length` counts UTF-8 bytes. The empty
String is false and any other String is true. An integer conversion
returns the signed decimal value or raises the corresponding conversion
error.

Addition concatenates the texts in order. An append replaces its
receiver with the concatenation after both operands have been read.
Comparisons use lexicographic order. `replace` gives a new String. A prefix or suffix test compares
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
MojoGrimoire.Interp.Arg.read 12995874260835769979

MojoGrimoire.Interp.Arg.text 8683556138968498059

MojoGrimoire.Interp.stringValue 11661507647507500336

MojoGrimoire.Core.stringUpper 12708157678191708262

MojoGrimoire.Core.stringLower 1524135086659761234

MojoGrimoire.Core.stringAffixMatches 3069569755890227316

MojoGrimoire.Core.intOfString 12552796595614973222

MojoGrimoire.Interp.stringResult 12162414944605218007

MojoGrimoire.Interp.countIn 5683089292279212206

MojoGrimoire.Interp.stringCount 567930059196395281

MojoGrimoire.Interp.stringIsCase 15827423845243722506

MojoGrimoire.Interp.stringRepeat 15951880454848996648

MojoGrimoire.Interp.stringJustify 15734127808034556141

MojoGrimoire.Interp.Arg.cell 13860902591516613625

MojoGrimoire.Interp.replaceIn 15548649093917179039

MojoGrimoire.Interp.stringReplace 17729343003785573548

MojoGrimoire.Interp.Value.hasStruct 10393060357940347956

MojoGrimoire.Interp.reprTypeName 11819797507711935565

MojoGrimoire.Interp.hexByte 16962508517438823462

MojoGrimoire.Interp.reprText 17194712342599124933

MojoGrimoire.Interp.reprValue 1192782669693452627

MojoGrimoire.Interp.reprValues 8752430137557386570

MojoGrimoire.Interp.stringFormat 15412628385756557605

MojoGrimoire.Interp.stringJoin 4641385699738588601

MojoGrimoire.Core.formatTemplate 15766538413868762508

MojoGrimoire.Interp.Value.show 1480919008395859874
```
