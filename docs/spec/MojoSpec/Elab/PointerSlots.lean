import VersoManual
import MojoGrimoire.Elab.PointerSlots
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What a pointer keeps alive" =>

:::moduleDocs
:::

A value lives until its last use, and a use of a pointer is a use of every
value that it may point to.

:::readable MojoGrimoire.Elab.originEnv MojoGrimoire.Elab.Slots.pointed MojoGrimoire.Elab.pointedBy MojoGrimoire.Elab.givenPointed MojoGrimoire.Elab.pointeeOrigins MojoGrimoire.Elab.Slots.pointers
*Rule: the last use through a pointer.* Each use of a variable that holds a
pointer is a use of all the places that its type names. So a value stays alive
while a pointer to it is used later, as it does for a reference. A pointer has
no destruction of its own.

A pointer that nothing uses again ends where it is made or assigned. Its end is
a use of the places in its declared type. In

```
var p: Pointer[T, origin_of(a, b)] = Pointer(to=a)
```

`b` is therefore still alive at the declaration, even when `p` is never used.
Making a pointer without an annotation uses only the place that it is made of.
:::

```pins
MojoGrimoire.Elab.originEnv 0

MojoGrimoire.Elab.Slots.pointed 0

MojoGrimoire.Elab.pointedBy 0

MojoGrimoire.Elab.givenPointed 0

MojoGrimoire.Elab.pointeeOrigins 0

MojoGrimoire.Elab.Slots.pointers 0
```
