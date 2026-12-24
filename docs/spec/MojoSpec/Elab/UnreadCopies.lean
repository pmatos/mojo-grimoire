import VersoManual
import MojoGrimoire.Elab.UnreadCopies
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Copies that nothing reads" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Elab.withoutDrop MojoGrimoire.Elab.copiesItself MojoGrimoire.Elab.unmadeCopy
*Rule: a copy that is not made.* A declaration or an assignment copies its
value into a whole variable when the value is a place, a call that returns a
reference, or the element that a loop over a borrowed list or array visits.
When the variable dies right after it, and is not the place that it copies,
no copy is made: no copy initializer
runs, and no destructor for the variable. A copy that copies the bits of a
type that is not register-passable is made all the same, and so is the copy of
the target of a pointer into the variable that the pointer may point to.
:::

:::readable MojoGrimoire.Elab.stripBlock_withoutDrop MojoGrimoire.Elab.stripBlock_unmadeCopy
*Theorem: the program stays the same.* Leaving out the copy changes only
the points of destruction: without them, the block is the one that was
written.
:::

```pins

MojoGrimoire.Elab.withoutDrop 5124192080700293996

MojoGrimoire.Elab.unmadeCopy 11505176552709409535

MojoGrimoire.Elab.stripBlock_withoutDrop 4111776020477505999

MojoGrimoire.Elab.stripBlock_unmadeCopy 13988976940392890788

MojoGrimoire.Elab.copiesItself 16734709289272506187
```
