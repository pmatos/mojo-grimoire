import VersoManual
import MojoGrimoire.Check.PartEnd
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.PartEnd`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Values that may end: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.cannotEndPart
A variable ends with its full history of touches. For a proper part,
only touches strictly inside it count. A field moved from a whole owner
carries that touch even when another branch moves the owner whole.
For example, after moving `q.a` whole, filling `q.a.a` and moving
it away leaves nothing to destroy at the next assignment to `q.a`.
Overwriting the new `q.a.a` while it still holds a value is rejected.
A tuple taken apart by a pattern may always end, with what is left in it.
:::

:::readable MojoGrimoire.Check.checkPartEnd
Every remaining initialized field and live part of a value must permit destruction before the value is replaced or destroyed: `partiallyDestroyed` otherwise.
:::

:::readable MojoGrimoire.Check.endsAnyway MojoGrimoire.Check.checkDropEnd
Two values end with whatever is left in them where an explicit program destroys them: a tuple taken apart, and a `deinit`
parameter destroyed whole, which happens where a `finally` gives it a field again after a `return`. So does the conditional destruction of a value being built.
:::

:::readable MojoGrimoire.Check.emptiedName MojoGrimoire.Check.checkDeath
*Rule: a death that only a call may bring.* A value whose type lacks `Deinitable` may not be destroyed where its variable ends, where an assignment replaces it, or where a branch or an error leaves it behind: `missingExplicitDestruction`, named after its variable. It is enough that one way to that point leaves a value there. Of a value that is only partly built, each part it holds dies on its own. `c^.deinit_with(f)` with a closure `f` takes each value out of `c` and
gives it to `f`, so nothing dies with `c` itself. But when `f` only borrows a value, that value dies after the call of `f`.
:::

```pins
MojoGrimoire.Check.emptiedName 8645299522401805890

MojoGrimoire.Check.cannotEndPart 16604848654402558483

MojoGrimoire.Check.checkPartEnd 14370700314392928892

MojoGrimoire.Check.endsAnyway 14305270020698401875

MojoGrimoire.Check.checkDropEnd 5425606946168168130

MojoGrimoire.Check.checkDeath 5887082965769537321
```
