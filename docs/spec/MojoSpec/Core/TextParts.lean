import VersoManual
import MojoGrimoire.Core.TextParts
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Parts of a text" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.splitBytes MojoGrimoire.Core.splitParts MojoGrimoire.Core.textItem MojoGrimoire.Core.textSlice
*Definition: a part by its position.* A position counts bytes, codepoints or
grapheme clusters from the start of the text. It is never adjusted: a position
before the start, past the end or inside a codepoint names no part. The part at one
position is the whole codepoint, or cluster, that starts there. The part
between two positions runs from the first up to the second, and there is none when
the second comes before the first. A bound left out is the start or the end.
:::

:::readable MojoGrimoire.Core.textStrip MojoGrimoire.Core.textRemove
*Definition: a text without its ends.* Stripping takes away the longest run of the
given characters at the left end, the right end or both. A prefix or a suffix is
taken away once, and only when the text has it.
:::

```pins

MojoGrimoire.Core.splitBytes 2841995698723014245

MojoGrimoire.Core.splitParts 8817578743328407615

MojoGrimoire.Core.textItem 632447271769389281

MojoGrimoire.Core.textSlice 6588112274842341468

MojoGrimoire.Core.textStrip 4491387078085181692

MojoGrimoire.Core.textRemove 9029035115941469500
```
