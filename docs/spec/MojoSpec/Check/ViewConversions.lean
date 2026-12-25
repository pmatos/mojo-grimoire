import VersoManual
import MojoGrimoire.Check.ViewConversions
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Views among overloads" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.viewConversions?
*Rule: views among overloads.* A view fits a parameter `Span[T, _]` for free, whatever it
may do to its elements. It fits a `MutSpan[T, _]` for free if it may change them, and not at
all otherwise. It fits an `ImmSpan[T, _]` for free if it may not change them, and as a converted
value otherwise. As `Span[T, _]` leaves two parameters open and the other two leave one, the
narrower type wins where both are free.
:::

```pins
MojoGrimoire.Check.viewConversions? 9969994604698828726
```
