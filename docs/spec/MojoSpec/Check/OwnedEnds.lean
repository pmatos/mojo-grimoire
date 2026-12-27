import VersoManual
import MojoGrimoire.Check.OwnedEnds
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Check.OwnedEnds` (ADR-2026-11-15-2030). Each block
explains declarations of that module and pins their fingerprint; the build
fails when the Lean changes under it.
-/

#doc (Manual) "How owners of values end: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.heldEnd MojoGrimoire.Check.heldDeinit
*Definition: owners of values that a call must destroy.* A `Deque[L]`, a `LinkedList[L]`, an
`OwnedPointer[L]` and an `ArcPointer[L]` are not `Deinitable` when `L` is not, also when they hold
nothing. `d^.deinit_with(f)` gives each value to `f` and ends the owner. Of several
`ArcPointer`s to one value, the last to end gives it to `f`.
:::

:::readable MojoGrimoire.Check.callableEnds
*Rule: function values with a `ref` parameter.* No function takes a value of the type `def(ref s: T) -> Int`, whose
origin nothing gives. So a dictionary of such values has no `deinit_with`, as no function could be given to it.
:::

:::readable MojoGrimoire.Check.readEndMethod MojoGrimoire.Check.endsWithRead MojoGrimoire.Check.readEndName MojoGrimoire.Check.keepsExplicit
*Rule: a function that only borrows.* The function `f` of `d^.deinit_with(f)` may take a value as
`var` or only borrow it, and for a dictionary the key and the value each in its own way. A value
that `f` only borrows is destroyed after the call. When its type is not `Deinitable`, this is
`missingExplicitDestruction`:

```
def look(l: L):
    print(l.n)

d^.deinit_with(look)
```
:::

```pins

MojoGrimoire.Check.heldEnd 17010708964902268243

MojoGrimoire.Check.heldDeinit 7772608542540059429

MojoGrimoire.Check.callableEnds 7319798222994699971

MojoGrimoire.Check.readEndMethod 1108323033199564644

MojoGrimoire.Check.endsWithRead 5307913411519973854

MojoGrimoire.Check.readEndName 15904286566853614826

MojoGrimoire.Check.keepsExplicit 4611942467149398014
```
