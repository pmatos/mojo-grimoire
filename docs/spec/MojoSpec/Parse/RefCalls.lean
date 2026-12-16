import VersoManual
import MojoGrimoire.Parse.RefCalls
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Parse.RefCalls` (ADR-2026-11-15-2030). Each block
explains declarations of that module and pins their fingerprint; the build
fails when the Lean changes under it.
-/

#doc (Manual) "Fields of calls: readable blocks" =>

:::moduleDocs
:::

A call that returns a reference names a location. Its fields, elements
and methods can be used as in `f(p).a`, `f(p)[0]` and `f(p).m()`.

:::readable MojoGrimoire.Parse.callPlace
*Rule: a call as a place.* Each occurrence has its own identity, even
when two calls have the same spelling. A call runs when its operand is
reached. In `print(g(), f(p).a)`, `g` runs first. In
`False and f(p).a == 0`, `f` never runs. In `while f(p).a < 3:`,
each test runs `f` anew. The returned location can be read later, like
any other place, and can be changed only through a mutable reference.
:::

```pins
MojoGrimoire.Parse.callPlace 9548827506539794802
```
