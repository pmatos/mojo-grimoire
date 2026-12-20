import VersoManual
import MojoGrimoire.Check.SplitParts
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.SplitParts`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Parts that die where paths split: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.fieldPlace MojoGrimoire.Check.strictlyBelow MojoGrimoire.Check.placeRoot MojoGrimoire.Check.assignedFields MojoGrimoire.Check.droppedParts
*Definition: fields assigned and parts destroyed.* A field place is a
field of a variable, at any depth, reached through fields only. The
fields assigned whole in some statements are the targets of their
assignments that are field places, at any depth; the parts they destroy
are those of their drops, at any depth.
:::

:::readable MojoGrimoire.Check.crossPart MojoGrimoire.Check.splitPart
*Rule: a part that dies on its own where paths split.* In the explicit
form of a body, an `if` whose one path destroys a part strictly below a
field of a variable that its other path assigns whole, and the first path
does not, holds a part that
dies on its own while the field is replaced: the program is
`partiallyDestroyed`. The first such part, in the order of the body, is
the one reported.
:::

```pins
MojoGrimoire.Check.fieldPlace 1362673908210488162

MojoGrimoire.Check.strictlyBelow 1485282388884625054

MojoGrimoire.Check.placeRoot 2237010801648342713

MojoGrimoire.Check.assignedFields 14531770366452032147

MojoGrimoire.Check.droppedParts 18128031093201951817

MojoGrimoire.Check.crossPart 14853849753475918998

MojoGrimoire.Check.splitPart 3451490259452434283
```
