import VersoManual
import MojoGrimoire.Parse.OutsidePointers
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Pointers outside the subset" =>

:::moduleDocs
:::

A variable or an argument that holds a pointer is within the subset where the
type says what the pointer may lead to.

:::readable MojoGrimoire.Parse.outsideHeldPointer MojoGrimoire.Parse.hidesPointer MojoGrimoire.Parse.pointersOutside
*Pointers outside the subset.* A pointer in a dictionary, or in another collection that is no list,
array, tuple or optional value, is outside the subset, unless its origin is `MutUntrackedOrigin`,
`ImmUntrackedOrigin` or `ImmStaticOrigin`.
:::

:::readable MojoGrimoire.Parse.iterates MojoGrimoire.Parse.passesOrigins
*Definition: pointers for type parameters.* A program that has type parameters and also
pointers, views or iterators outside the head of a loop may give a type parameter the type of one, which names an origin. Such
a program is read as one with compile-time code.
:::

```pins
MojoGrimoire.Parse.passesOrigins 14940108552706197615

MojoGrimoire.Parse.outsideHeldPointer 5738527258721383503

MojoGrimoire.Parse.hidesPointer 338704159605623448

MojoGrimoire.Parse.pointersOutside 1669207679301377082

MojoGrimoire.Parse.iterates 10064015144121257765
```
