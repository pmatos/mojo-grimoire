import VersoManual
import MojoGrimoire.Core.StringAffix
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "String prefixes and suffixes" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.stringAffixMatches
*Byte interval.* Both tests use an interval of UTF-8 bytes that
includes the start and excludes the end. Positions within the text
must be on code point boundaries.

An end of `-1` means the byte length of the text. Every other
negative offset, including a start of `-1`, counts back from the
byte length and stops at zero. An end past the text is reduced
to the byte length. A start past the end makes either test false,
even for an empty string. An empty string matches whenever the
start is at or before the end.

The entire string to match must fit in the interval. Its bytes must
agree exactly, including any zero bytes. For example, `é` does not
match `e` followed by the combining acute accent `U+0301`.
:::

:::readable MojoGrimoire.Core.stringStartsWith MojoGrimoire.Core.stringEndsWith (pin := MojoGrimoire.Core.stringAffixMatches)
*Testing either edge.* For a string `s`, `s.startswith(word, start, end)`
tests for `word` at the start of the interval. The test
`s.endswith(word, start, end)` looks for `word` ending exactly at
the end of the interval. Both offsets are optional. The start
defaults to zero and the end defaults to `-1`.

For example, in `Aé💡!` the interval from byte 1 to byte 7 contains
`é💡`. Within it, `é` is a prefix and `💡` is a suffix. Leaving out
the end extends the interval through `!`, so `💡` ceases to be a suffix.
:::

```pins
MojoGrimoire.Core.stringAffixMatches 16656637012084168879

MojoGrimoire.Core.stringStartsWith 1996761339849852441

MojoGrimoire.Core.stringEndsWith 11206241964065625910
```
