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
*Rule: a call as a place.* Each occurrence in a function has its own
identity, even when two calls have the same spelling. A call runs when its operand is
reached. In `print(g(), f(p).a)`, `g` runs first. In
`False and f(p).a == 0`, `f` never runs. In `while f(p).a < 3:`,
each test runs `f` anew. The returned location can be read later, like
any other place, and can be changed only through a mutable reference.
:::

:::readable MojoGrimoire.Parse.saveDestination
*Rule: a destination used twice.* To save the writable target of an
augmented assignment, save the base location and the values of the
computed indices in order. In `xs[f(p).a] += 1`, the index is evaluated
once, and the read and the write both use it. When `n` is an `Int`, the
write of `n[f(p).a] += g()` reads the index after `g` runs. So the location
that `f` returns is saved, and not the value in it. An element that a later saved index
subscripts is bound to a reference before that index is evaluated.
*Destinations of writes* says which targets are saved.
:::

```pins
MojoGrimoire.Parse.callPlace 9548827506539794802

MojoGrimoire.Parse.saveDestination 1300085670509320573
```
