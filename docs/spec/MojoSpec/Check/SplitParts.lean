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

:::readable MojoGrimoire.Check.sourceBodies MojoGrimoire.Check.checkSplitParts
*Definition: the bodies of a program.* They are those that its source writes:
of its functions, in the order of their declarations, and then of the members
of each struct. The rule above holds for each of them, and the first body that
breaks it is the one reported.
:::

```pins
MojoGrimoire.Check.fieldPlace 5604778490975547689

MojoGrimoire.Check.strictlyBelow 2885985283812058810

MojoGrimoire.Check.placeRoot 10118498734787293456

MojoGrimoire.Check.assignedFields 584020331371673728

MojoGrimoire.Check.droppedParts 12374754858270707699

MojoGrimoire.Check.crossPart 1624528404980945223

MojoGrimoire.Check.splitPart 5268416543891721955

MojoGrimoire.Check.checkSplitParts 15990684382128823207

MojoGrimoire.Check.sourceBodies 15351563697874847144
```
