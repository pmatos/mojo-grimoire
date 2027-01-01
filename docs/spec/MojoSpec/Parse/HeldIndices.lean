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

:::readable MojoGrimoire.Parse.TyEnv.readingGetter MojoGrimoire.Parse.heldForRef? MojoGrimoire.Parse.convertedFrom
*Rule: an index that a getter gives, taken by reference.* In `s[t[k]] += v`, where the getter of
`s` declares its index `ref`, `t[k]` is read once, and what it gives is kept until the statement
ends: the getter and the setter of `s` both take the kept value. So it is for `s[[t[k]]] += v`, where the
index is a list with that one element. Where the getter of `s` takes its index by value,
`t[k]` is read again for the setter. An index that is converted for a `ref` parameter, as `1` in `s[1] += v`, is
converted once and kept in the same way, unless the setter owns its index and the type of the index has no implicit copy.
:::

```pins

MojoGrimoire.Parse.heldForRef? 9089481308693968437

MojoGrimoire.Parse.convertedFrom 2979626539638213532

MojoGrimoire.Parse.TyEnv.readingGetter 5149691986674825271

```
