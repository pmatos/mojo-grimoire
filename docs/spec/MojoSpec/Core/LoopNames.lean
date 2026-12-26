import VersoManual
import MojoGrimoire.Core.LoopNames
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The element of a loop: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.nextName MojoGrimoire.Core.iteratorName MojoGrimoire.Core.asksNext MojoGrimoire.Core.isNextElement
*Definition: the element of an iterator.* A hidden variable holds what `__next__` gives. The
method builds its result there, so nothing moves it, although `__next__` may raise. In a loop that runs one round at most, it is the name of the loop itself that holds it.
Another hidden variable holds the iterator.
:::

```pins

MojoGrimoire.Core.nextName 16100637789658366374

MojoGrimoire.Core.isNextElement 4674571310417695229

MojoGrimoire.Core.iteratorName 18080496040994640222

MojoGrimoire.Core.asksNext 12792506420895342336
```
