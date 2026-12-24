import VersoManual
import MojoGrimoire.Core.TextSplit
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Cutting a text" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.lessCut MojoGrimoire.Core.splitAt MojoGrimoire.Core.textSplit
*Definition: cutting at a separator.* `t.split(u, n)` gives the parts of $`t` between
the occurrences of $`u`, found from the left without overlap. At most $`n` cuts are
made, and the last part is the rest. Two occurrences side by side have an empty part
between them. The empty separator cuts around every codepoint, with an empty part
at each end, whatever $`n` is.
:::

:::readable MojoGrimoire.Core.splitRuns MojoGrimoire.Core.textSplitSpace
*Definition: cutting at whitespace.* `t.split()` gives the parts of $`t` between runs of
whitespace. None is empty, so a text of whitespace has none. After the last cut that
a limit allows, the rest is one part, with the whitespace at its end.
:::

:::readable MojoGrimoire.Core.splitEnds MojoGrimoire.Core.textLines
*Definition: lines.* `t.splitlines()` gives the lines of $`t` without the characters that
end them, and `t.splitlines(True)` with them. `"\r\n"` ends one line. An end of
line at the end of $`t` begins no further line, and the empty text has none.
:::

```pins

MojoGrimoire.Core.lessCut 4895281684359635815

MojoGrimoire.Core.splitAt 15705870820619423247

MojoGrimoire.Core.textSplit 12692271163504370362

MojoGrimoire.Core.splitRuns 9229673982350546562

MojoGrimoire.Core.textSplitSpace 7996010130945108784

MojoGrimoire.Core.splitEnds 9186674577945939307

MojoGrimoire.Core.textLines 196530355152042517
```
