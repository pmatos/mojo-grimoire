import VersoManual
import MojoGrimoire.Core.LoopNames
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The element of a loop: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.nextName MojoGrimoire.Core.isNextElement
*Definition: the element of an iterator.* A hidden variable holds what `__next__` gives. The
method builds its result there, so nothing moves it, although `__next__` may raise.
:::

```pins

MojoGrimoire.Core.nextName 16100637789658366374

MojoGrimoire.Core.isNextElement 9459106803318677689
```
