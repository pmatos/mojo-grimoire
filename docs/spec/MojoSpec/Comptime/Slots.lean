import VersoManual
import MojoGrimoire.Comptime.Slots
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The place of a body: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.Slot.owner MojoGrimoire.Comptime.Slot.place MojoGrimoire.Comptime.setBody
*Definition: the place of a body.* A body belongs to a function, or to an initializer, the
destructor or a method of a struct. Expansion reads one at a time, and an error in it is reported
at that place.
:::

```pins
MojoGrimoire.Comptime.Slot.owner 9440234507689729329

MojoGrimoire.Comptime.Slot.place 15056738379262088765

MojoGrimoire.Comptime.setBody 3154066961541491113
```
