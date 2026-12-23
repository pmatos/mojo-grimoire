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

```pins

MojoGrimoire.Core.decodeFrom 17628447001072854979

MojoGrimoire.Core.decodeUtf8 13714126725468050071
```
