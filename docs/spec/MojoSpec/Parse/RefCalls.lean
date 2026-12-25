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

:::readable MojoGrimoire.Parse.saveDestination MojoGrimoire.Parse.bindElement MojoGrimoire.Parse.saveLate MojoGrimoire.Parse.LateSave
*Rule: a destination used twice.* To save the writable target of an
augmented assignment, save the base location and the values of the
computed indices in order. In `xs[f(p).a] += 1`, the index is evaluated
once, and the read and the write both use it. When `n` is an `Int`, the
write of `n[f(p).a] += g()` reads the index after `g` runs. So the location
that `f` returns is saved, and not the value in it. The same holds when the
index is such a call itself, or a literal of one element that holds it: in
`n[h(p)] += g()`, where `h` returns a reference, `h` runs before `g`, and the
reference is read after it. An element that a later saved index
subscripts is bound to a reference before that index, or a call in it, is
evaluated. An element of an `Int` has no location of its own, so in
`xs[0][0][f()] += 1` the reference is bound to `xs[0]`.
Of the index of a subscript that the write reads late, a place and a subscript read late are
walked into, what runs no call stays, and anything else is saved once
(`LateSave`): in `n[z[g()]] += 1`, `g` runs once, and `z`'s getter twice.
*Destinations of writes* says which targets are saved.
:::

:::readable MojoGrimoire.Parse.targetCall
*Definition: the call behind a destination.* The call that gives the place in
which a destination lies is the one at the root of the fields and subscripts of
the destination. A call in an index is not.
:::

```pins
MojoGrimoire.Parse.targetCall 13850750754608630769

MojoGrimoire.Parse.callPlace 16136561745295409303

MojoGrimoire.Parse.saveDestination 14100079108243466380

MojoGrimoire.Parse.saveLate 3101376205217661100

MojoGrimoire.Parse.bindElement 17673682092952613578

MojoGrimoire.Parse.LateSave 2811714900905482298
```
