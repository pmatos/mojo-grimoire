import VersoManual
import MojoGrimoire.Elab.Flat
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Elab.Flat`
(ADR-2026-11-15-2030).
-/

#doc (Manual) "Writes that a statement can observe" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Elab.Flat.simple MojoGrimoire.Elab.Flat.candidates MojoGrimoire.Elab.Flat.candidates_cover
*Definition.* A simple statement contains no child block. An initialized
declaration can retain the assigned parts of its variable. An assignment
can retain the proper parts among the slots it defines. A store through
a reference defines no slot of its own. When the only possible write is
to a whole variable, or there are no writes, there is no part to retain
regardless of what the name denotes. A single field can still be a
candidate. These candidates cover every proper part the statement defines.
:::

```pins
MojoGrimoire.Elab.Flat.simple 17432952295744969529

MojoGrimoire.Elab.Flat.candidates 17872081590125168370

MojoGrimoire.Elab.Flat.candidates_cover 18025616244164052615
```
