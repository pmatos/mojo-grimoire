import VersoManual
import MojoGrimoire.Check.HoldsAll
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.HoldsAll`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Holding all of a part: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.ValidPath MojoGrimoire.Check.partTy_unknown MojoGrimoire.Check.partTy_append MojoGrimoire.Check.ValidPath.prefix MojoGrimoire.Check.ValidPath.field
A valid path descends from the variable along fields: each step names a field of the type of the part above it. Every prefix of a valid path is valid, and so is a valid path extended by a field of its part. No path names a part of the unknown type, and the type of a part below a part is the type of the path from it.
:::

:::readable MojoGrimoire.Check.length_le_depth MojoGrimoire.Check.holdsAll.go_mono MojoGrimoire.Check.holdsAll.go_meets MojoGrimoire.Check.holdsAll.go_enough MojoGrimoire.Check.holdsAll_iff
Whether the parts that may hold a value hold all of a part is decided by descending through fields, as deep as the deepest of those parts. Descending further changes nothing: more depth keeps a positive answer, a positive answer at a part needs one of the parts at or above it or one deeper than it, and the depth of the deepest part is always enough. So the parts hold all of a part exactly when some depth shows it.
:::

:::readable MojoGrimoire.Check.holdsAll_of_prefix MojoGrimoire.Check.holdsAll_of_fields MojoGrimoire.Check.holdsAll_field MojoGrimoire.Check.holdsAll_below
Parts hold all of a part when one of them is at or above it, and when they hold all of each field of a struct part. Holding all of a part, they hold all of each of its fields, and of each part below it along a valid path.
:::

:::readable MojoGrimoire.Check.holdsAll_trans MojoGrimoire.Check.holdsAll_mono
Holding is transitive: when a list of parts holds all of a part, any list that holds all of each valid part of the first holds all of it too. A list keeps holding all of a part when each of its parts related to that part is replaced by a part at or above it; parts apart from it never matter.
:::

```pins
MojoGrimoire.Check.ValidPath 11656188213702068927

MojoGrimoire.Check.partTy_unknown 13851919711917086027

MojoGrimoire.Check.partTy_append 18055786604005572606

MojoGrimoire.Check.ValidPath.prefix 4263119371851784212

MojoGrimoire.Check.ValidPath.field 7231027315372140950

MojoGrimoire.Check.length_le_depth 10231883566011902922

MojoGrimoire.Check.holdsAll.go_mono 8406889831916208670

MojoGrimoire.Check.holdsAll.go_meets 2303880619113767422

MojoGrimoire.Check.holdsAll.go_enough 13222880018931918618

MojoGrimoire.Check.holdsAll_iff 15658045302457900016

MojoGrimoire.Check.holdsAll_of_prefix 15449592404590540542

MojoGrimoire.Check.holdsAll_of_fields 9028175791932727254

MojoGrimoire.Check.holdsAll_field 14351052527683106319

MojoGrimoire.Check.holdsAll_below 11816878810502440607

MojoGrimoire.Check.holdsAll_trans 3277408110329157516

MojoGrimoire.Check.holdsAll_mono 1703526992063453311
```
