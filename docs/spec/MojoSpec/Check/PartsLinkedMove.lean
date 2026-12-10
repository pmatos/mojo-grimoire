import VersoManual
import MojoGrimoire.Check.PartsLinkedMove
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.PartsLinkedMove`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Moving out keeps the marks linked: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.moved_above MojoGrimoire.Check.PartsLinked.moved
Moving a value out of a valid part of a variable, or destroying it, keeps the marks of its record linked, when every struct names each of its fields once. Each part strictly above the moved part has the moved part below it, so it counts as split; a part that may hold a value and is split off is a field of a part strictly above the moved part.
:::

:::readable MojoGrimoire.Check.accepted_fields_distinct
In an accepted program every struct names each of its fields once.
:::

```pins
MojoGrimoire.Check.moved_above 2515845706687150853

MojoGrimoire.Check.PartsLinked.moved 13174100613958014559

MojoGrimoire.Check.accepted_fields_distinct 4036551971097061787
```
