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

:::readable MojoGrimoire.Interp.Value.hasStruct MojoGrimoire.Interp.reprCall MojoGrimoire.Interp.writtenRepr MojoGrimoire.Interp.stringFormat MojoGrimoire.Interp.stringJoin MojoGrimoire.Interp.heldText (pin := MojoGrimoire.Core.formatTemplate) (pin := MojoGrimoire.Interp.Value.show) (pin := MojoGrimoire.Core.textRepr)
*Joining and formatting.* `sep.join(xs)` writes the elements of `xs`
as `print` writes them, with `sep` between them: `",".join([1, 2])` is
`1,2`. `t.format(a, b, …)` writes the pieces of its template `t` in
order, each field as `print` writes its argument, or as its
representation with `!r`. A representation writes text in single
quotes, escaping a quote, a backslash and the ASCII control characters
(`'it\'s'`, `'\x01'`), a number with its type, as `Int(1)` or `Float32(0.5)`, a `Bool` as `True` or
`False`, and a list or an array with its type and the representations
of its elements, as `List[SIMD[DType.int, 1]]([Int(1), Int(2)])` (`typeText`).
A `Scalar[DType.bool]` is `SIMD[DType.bool, 1](True)`. A
template error is raised with its message.

A struct among these is written by its own writer, or for `!r` as `repr` writes
it. `format` writes each field to a new `String`, once and with no counting.
`join` first counts every element. If the text has no more than 23 bytes, it
then writes the first element alone, and each other one together with the
separator, as `w.write(sep, x)` does, which counts it again. A longer text gets
each element once more.
An operation that reads a `StaticString` or a character reads its text (`heldText`). That of a
character is the one to four bytes that it has in a text.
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
:::readable MojoGrimoire.Interp.textValue (pin := MojoGrimoire.Core.textFind) (pin := MojoGrimoire.Core.graphemes) (pin := MojoGrimoire.Core.textOrd) (pin := MojoGrimoire.Core.textAscii) (pin := MojoGrimoire.Core.floatOfText)
*Operations that read a text.* Each gives what the definitions of its name say,
for the text as it is when the operation runs, after the arguments. `find` and
`rfind` give an optional value that holds the position, or an empty one.
:::

:::readable MojoGrimoire.Interp.Arg.operand
*Text from bytes.* The bytes that an operation reads are those that the view shows when it
runs. Bytes that are not checked and spell no text give no value here.
:::

:::readable MojoGrimoire.Interp.gatherValue
*Lists of views.* A view that is added comes after the others. `v in l` compares the texts that
the views show.
:::

:::readable MojoGrimoire.Interp.stringValue (pin := MojoGrimoire.Core.stringUpper) (pin := MojoGrimoire.Core.stringLower) (pin := MojoGrimoire.Core.stringAffixMatches) (pin := MojoGrimoire.Core.integerOfText)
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
MojoGrimoire.Interp.Arg.read 15426421189072208981

MojoGrimoire.Interp.Arg.text 13680594262740157317

MojoGrimoire.Interp.stringValue 10963702937954198002

MojoGrimoire.Core.stringUpper 13762860404100406425

MojoGrimoire.Core.stringLower 12995069881913597477

MojoGrimoire.Core.stringAffixMatches 16656637012084168879

MojoGrimoire.Core.integerOfText 14891151995127345376

MojoGrimoire.Interp.stringResult 9086881216493710083

MojoGrimoire.Interp.countIn 8368126203256578751

MojoGrimoire.Interp.stringCount 5413914426983352144

MojoGrimoire.Interp.stringIsCase 10242482704832131248

MojoGrimoire.Interp.stringRepeat 9913811932121833210

MojoGrimoire.Interp.stringJustify 11837070871904378399

MojoGrimoire.Interp.Arg.cell 15342157288140346335

MojoGrimoire.Interp.replaceIn 3134164442832557849

MojoGrimoire.Interp.stringReplace 14934544153759848765

MojoGrimoire.Interp.Value.hasStruct 2676052452713137259

MojoGrimoire.Interp.stringFormat 16109885915232244346

MojoGrimoire.Interp.stringJoin 6078856893514421088

MojoGrimoire.Core.formatTemplate 13751744884269837875

MojoGrimoire.Interp.Value.show 3843744595027837951

MojoGrimoire.Core.textRepr 14659432664099544836

MojoGrimoire.Interp.textValue 15664603904041004258

MojoGrimoire.Core.textFind 12047833150974110332

MojoGrimoire.Core.graphemes 36459499948278349

MojoGrimoire.Core.textOrd 6620426708283014004

MojoGrimoire.Core.textAscii 16562877694147745073

MojoGrimoire.Core.floatOfText 5922401261535300332

MojoGrimoire.Interp.Arg.operand 2056265402362332585

MojoGrimoire.Interp.reprCall 4473847425358714340

MojoGrimoire.Interp.writtenRepr 12150372335072149260

MojoGrimoire.Interp.heldText 10514289291460738106

MojoGrimoire.Interp.gatherValue 8250843536777894930
```
