import VersoManual
import MojoGrimoire.Core.ForeignText
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What functions of C on texts compute: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.compareBytes
*Definition: comparison.* Two texts compare as the first two bytes that differ
do. The result is the difference of these bytes, where C promises no more than
its sign.
:::

:::readable MojoGrimoire.Core.findBytes MojoGrimoire.Core.nextWord
*Definition: search.* `strstr` finds the first place where one text stands in
another, and the empty text stands at the start of every text. `strtok` skips
the bytes that separate words, and gives the word up to the next such byte.
:::

:::readable MojoGrimoire.Core.characterTest?
*Definition: kinds of characters.* `isalpha` and its like know the characters of
ASCII and no others. For a character that passes, each gives a number of its
own that is not 0, where C promises no more than that.
:::

```pins
MojoGrimoire.Core.compareBytes 4652914842471403599

MojoGrimoire.Core.findBytes 5707674943346218540

MojoGrimoire.Core.nextWord 4362319902782176802

MojoGrimoire.Core.characterTest? 5916839744623288011
```
