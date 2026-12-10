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

:::moduleDocs (fingerprint := "8518940827810023225")
:::

:::readable MojoGrimoire.Check.moved_above MojoGrimoire.Check.PartsLinked.moved (fingerprint := "13898129076362382389")
Moving a value out of a valid part of a variable, or destroying it, keeps the marks of its record linked, when every struct names each of its fields once. Each part strictly above the moved part has the moved part below it, so it counts as split; a part that may hold a value and is split off is a field of a part strictly above the moved part.
:::

:::readable MojoGrimoire.Check.accepted_fields_distinct (fingerprint := "4036551971097061787")
In an accepted program every struct names each of its fields once.
:::
