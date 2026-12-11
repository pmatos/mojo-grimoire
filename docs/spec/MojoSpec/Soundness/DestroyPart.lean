import VersoManual
import MojoGrimoire.Soundness.DestroyPart
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Destroying places" =>

:::moduleDocs
:::

A place of the store is a cell or a part of one. Destroying the value in a place takes it out, leaving its blank, and then destroys it. This section follows several places destroyed one after the other, where no two share a part: each destruction leaves the others as they were.

:::readable MojoGrimoire.Soundness.partAt MojoGrimoire.Soundness.RefApart MojoGrimoire.Soundness.RefApart.symm
*Definition: places and their parts.* A reference names the part that its path reaches in its cell. Two references are apart when they are in different cells, or when their paths part ways; the relation is symmetric.
:::

:::readable MojoGrimoire.Soundness.Spares MojoGrimoire.Soundness.Spares.refl MojoGrimoire.Soundness.Spares.trans MojoGrimoire.Soundness.Spares.mono
*Definition: what a change spares.* A change of the store spares what is outside some places when every cell remains, possibly beside new ones, and every part apart from all of those places is the same as before. Changing nothing spares everything. Two changes in a row spare what is outside the places of both, and what is outside some places is spared outside any places that include them.
:::

:::readable MojoGrimoire.Soundness.Spares.cells MojoGrimoire.Soundness.Spares.overwrites MojoGrimoire.Soundness.Spares.push
A change that spares everything keeps each cell of the old store, so it overwrites no variable. Allocating a cell is such a change.
:::

:::readable MojoGrimoire.Soundness.inspectRun MojoGrimoire.Soundness.writeRun MojoGrimoire.Soundness.writeStuck MojoGrimoire.Soundness.writePart
Inspecting a place gives its part, whether or not it holds a value, and changes nothing. Writing a place replaces its part in its cell, and is stuck when the path leads nowhere. Writing over a part that is not `uninit` puts the new value there and spares every part apart from it.
:::

:::readable MojoGrimoire.Soundness.Destroys MojoGrimoire.Soundness.Due MojoGrimoire.Soundness.Due.spared
*Definition: places that are due.* A value can be destroyed when it holds something and destroying it, from any state, is safe and spares the whole store. A place is due when it holds such a value, or when it holds nothing and its destruction is conditional. A change that spares a place keeps it due.
:::

:::readable MojoGrimoire.Soundness.Cleared MojoGrimoire.Soundness.Cleared.nil MojoGrimoire.Soundness.Cleared.trans MojoGrimoire.Soundness.Cleared.cons
*Definition: cleared places.* Some places are cleared when each of them holds nothing and every part apart from them is spared. No places are cleared by changing nothing. Clearing some places and then others, all apart from the first, clears them all, and so does clearing one place and then a list of others, all apart from it.
:::

:::readable MojoGrimoire.Soundness.destroyDue
Destroying a place that is due clears it.
:::

:::readable MojoGrimoire.Soundness.destroyed_once MojoGrimoire.Soundness.read_destroyed
An unconditional destruction of a place that holds nothing is stuck, whenever there is a step of fuel to destroy with, and so is a read of it. So a run that never gets stuck never destroys an emptied place unconditionally, and never reads one.
:::

:::readable MojoGrimoire.Soundness.destroyEach MojoGrimoire.Soundness.forM_filter
Actions that each clear a place of their own when it is due, run in order on places that are apart and due, clear them all. Acting only on the elements of a list that a test selects is acting on the selected elements in order.
:::

:::readable MojoGrimoire.Soundness.dropAllDue
The values that an operation destroys, in places that are apart and due, are all cleared.
:::

:::readable MojoGrimoire.Soundness.destroyOwnedDue
When a function returns, the variables it owns, in places that are apart and each of which holds a value that can be destroyed or holds nothing, are all cleared, and nothing else changes.
:::

:::readable MojoGrimoire.Soundness.dropOf MojoGrimoire.Soundness.dropStmtDue MojoGrimoire.Soundness.dropsThen
A drop statement names a place, and says whether its destruction is conditional. Running it on a place that is due clears the place and keeps the variables in scope. A block that starts with drops of places that are apart and due clears them in order, and then runs the rest of the block from the store they leave.
:::

```pins
MojoGrimoire.Soundness.partAt 6632041882729753353

MojoGrimoire.Soundness.RefApart 17503796627027693015

MojoGrimoire.Soundness.RefApart.symm 18248228675904717079

MojoGrimoire.Soundness.Spares 1450227825164047112

MojoGrimoire.Soundness.Spares.refl 14202285966231323861

MojoGrimoire.Soundness.Spares.trans 2835743922474459494

MojoGrimoire.Soundness.Spares.mono 5761404688931503823

MojoGrimoire.Soundness.Spares.cells 16826031099091168935

MojoGrimoire.Soundness.Spares.overwrites 7509994067892585476

MojoGrimoire.Soundness.Spares.push 2132203936964482938

MojoGrimoire.Soundness.inspectRun 12316045113853047359

MojoGrimoire.Soundness.writeRun 17082401656216735254

MojoGrimoire.Soundness.writeStuck 7126878383283301289

MojoGrimoire.Soundness.writePart 14630134257870578193

MojoGrimoire.Soundness.Destroys 8928498592567561429

MojoGrimoire.Soundness.Due 8690080511747617798

MojoGrimoire.Soundness.Due.spared 9457541669943998942

MojoGrimoire.Soundness.Cleared 14427456077599006140

MojoGrimoire.Soundness.Cleared.nil 2820507314308828749

MojoGrimoire.Soundness.Cleared.trans 17683447817046682440

MojoGrimoire.Soundness.Cleared.cons 11395248666688589689

MojoGrimoire.Soundness.destroyDue 11734476785598305595

MojoGrimoire.Soundness.destroyed_once 15787939468979853081

MojoGrimoire.Soundness.read_destroyed 16471929885619987363

MojoGrimoire.Soundness.destroyEach 4309096310086567061

MojoGrimoire.Soundness.forM_filter 12633610846274758350

MojoGrimoire.Soundness.dropAllDue 9809646124379454881

MojoGrimoire.Soundness.destroyOwnedDue 9067192691331829373

MojoGrimoire.Soundness.dropOf 11929142559983751825

MojoGrimoire.Soundness.dropStmtDue 2437957881583702995

MojoGrimoire.Soundness.dropsThen 6339207285971481462
```
