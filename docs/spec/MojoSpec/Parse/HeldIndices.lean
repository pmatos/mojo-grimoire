import VersoManual
import MojoGrimoire.Parse.HeldIndices
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Parse.HeldIndices` (ADR-2026-11-15-2030). Each block
explains declarations of that module and pins their fingerprint; the build
fails when the Lean changes under it.
-/

#doc (Manual) "Kept indices: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.heldForRef?
*Rule: an index that a getter gives, taken by reference.* In `s[t[k]] += v`, where the getter of
`s` declares its index `ref`, `t[k]` is read once, and what it gives is kept until the statement
ends: the getter and the setter of `s` both take the kept value. So it is for `s[[t[k]]] += v`, where the
index is a list with that one element. Where the getter of `s` takes its index by value,
`t[k]` is read again for the setter.
:::

```pins

MojoGrimoire.Parse.heldForRef? 251915242273233593
```
