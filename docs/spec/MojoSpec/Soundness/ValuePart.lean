import VersoManual
import MojoGrimoire.Soundness.ValuePart
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The parts of a value" =>

:::moduleDocs
:::

A path of fields and elements names a part of a value. Replacing one part leaves every part alone that is neither inside it nor around it, which lets the fields of a struct be moved, destroyed and given again one by one.

:::readable MojoGrimoire.Soundness.blank_empty MojoGrimoire.Soundness.blankFields_empty MojoGrimoire.Soundness.empty_unreadable MojoGrimoire.Soundness.initialized_present
What is left of a value that was taken out of its place holds nothing, and so does each of its fields. A value that holds nothing cannot be read, so a value that can be read holds something.
:::

:::readable MojoGrimoire.Soundness.lookup_replace
Once the fields of a given name hold a new value, looking up that name finds the new value if there was such a field, and looking up any other name finds what it found before.
:::

:::readable MojoGrimoire.Soundness.Diverge MojoGrimoire.Soundness.Diverge.symm MojoGrimoire.Soundness.Diverge.tail
*Definition: paths that part ways.* Two paths part ways when neither is a prefix of the other, so that the parts they name share nothing. The relation is symmetric, and it holds of what follows a first step that both paths share.
:::

:::readable MojoGrimoire.Soundness.get_set MojoGrimoire.Soundness.get_set_apart MojoGrimoire.Soundness.set_of_get
Replacing the part that a path names makes the new value the part there, and keeps every part whose path parts ways with it. A part that is not `uninit` can be replaced.
:::

```pins
MojoGrimoire.Soundness.blank_empty 6717464309933866983

MojoGrimoire.Soundness.blankFields_empty 9379138232417785191

MojoGrimoire.Soundness.empty_unreadable 6599700165086347073

MojoGrimoire.Soundness.initialized_present 15798507303613648630

MojoGrimoire.Soundness.lookup_replace 4548847015335094655

MojoGrimoire.Soundness.Diverge 3561285193017884826

MojoGrimoire.Soundness.Diverge.symm 13500665383626990635

MojoGrimoire.Soundness.Diverge.tail 5009896453017680810

MojoGrimoire.Soundness.get_set 13459958314229367092

MojoGrimoire.Soundness.get_set_apart 12664119454956103502

MojoGrimoire.Soundness.set_of_get 149258635113761005
```
