import VersoManual
import MojoGrimoire.Core.TextSearch
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What a text holds" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.textFind (pin := MojoGrimoire.Core.stringAffixMatches)
*Definition: the position of a text in another.* $`\mathit{find}(t, u, i)` is the
least position in $`t`, counted in bytes, that is at least $`i` and where the
bytes of $`u` begin. The last such position is $`\mathit{rfind}(t, u, i)`. A
negative $`i` counts from the end of $`t` and stops at 0. There is no position
for an $`i` past the end. The empty text is found at every position, the end
included.
:::

:::readable MojoGrimoire.Core.wideSpace MojoGrimoire.Core.onlySpace MojoGrimoire.Core.onlyPrintable (pin := MojoGrimoire.Core.asciiSpace)
*Definition: whitespace and printable text.* Whitespace is a spacing character,
`U+0085`, `U+2028` or `U+2029`. `t.is_ascii_whitespace()` holds when $`t`
is not empty and holds nothing else. `t.is_ascii_printable()` holds when every
character of $`t` is one from the space to `~`, as for the empty text.
:::

:::readable MojoGrimoire.Core.onlyNewlines MojoGrimoire.Core.endsLine
*Definition: ends of lines.* `v.isnewline()` holds when $`v` is not empty and holds only
the characters that end a line.
:::

:::readable MojoGrimoire.Core.textOrd MojoGrimoire.Core.codepoint?
*Definition: codepoints and numbers.* `ord(t)` is the number of the one codepoint of
$`t`. A text with none, or with more than one, raises an error whose message
says how many it has. A number names a codepoint unless it is negative, that of
a surrogate, or above `0x10FFFF`.
:::

:::readable MojoGrimoire.Core.textConstants
*Definition: the constants of `String`.* Each is a literal. `String.printable` holds
the digits, the letters, the punctuation and six characters of whitespace, in
this order.
:::

```pins
MojoGrimoire.Core.textFind 12047833150974110332

MojoGrimoire.Core.stringAffixMatches 16656637012084168879

MojoGrimoire.Core.wideSpace 413559382206433973

MojoGrimoire.Core.onlySpace 14641582348804179063

MojoGrimoire.Core.onlyPrintable 5448960716645114353

MojoGrimoire.Core.asciiSpace 15312375646161000688

MojoGrimoire.Core.textOrd 6620426708283014004

MojoGrimoire.Core.codepoint? 1463445790575391752

MojoGrimoire.Core.textConstants 5017545281514735721

MojoGrimoire.Core.onlyNewlines 7203180650704742611

MojoGrimoire.Core.endsLine 15168114913895291351
```
