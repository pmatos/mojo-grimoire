import VersoManual
import MojoGrimoire.Core.TextBytes
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Text from bytes" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.decodeFrom MojoGrimoire.Core.decodeUtf8
*Definition: the text that bytes spell.* Bytes spell a text when they are the UTF-8 form of
its characters, one after the other. Otherwise the first position at which no
character starts is the position of the error.
:::

:::readable MojoGrimoire.Core.brokenLength MojoGrimoire.Core.decodeLossilyFrom MojoGrimoire.Core.decodeLossily
*Definition: the text that any bytes spell.* The mark U+FFFD stands for bytes that spell no
character: one mark for each longest run of bytes that starts a character without ending
it, and one for each byte that starts none.
:::

```pins

MojoGrimoire.Core.decodeFrom 17628447001072854979

MojoGrimoire.Core.decodeUtf8 13714126725468050071

MojoGrimoire.Core.brokenLength 545901202289444708

MojoGrimoire.Core.decodeLossilyFrom 10217180359727053000

MojoGrimoire.Core.decodeLossily 5801922512199404253
```
