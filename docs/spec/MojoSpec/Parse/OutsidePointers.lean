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

:::readable MojoGrimoire.Parse.outsideAnyPointer MojoGrimoire.Parse.endShows MojoGrimoire.Parse.TyEnv.endsShow MojoGrimoire.Parse.TyEnv.holdsAny MojoGrimoire.Parse.TyEnv.pointerValueOutside MojoGrimoire.Parse.TyEnv.pointerAssignOutside MojoGrimoire.Parse.TyEnv.heldCopyOutside MojoGrimoire.Parse.TyEnv.pointerLookOutside MojoGrimoire.Parse.TyEnv.pointerArgOutside
*Pointers to any origin outside the subset.* In a function with a variable whose destruction runs code, some
expressions with a pointer to any origin are outside the subset: one that only looks at the
pointer, such as `p == q` or `_ = p`, and a call that is given such a pointer when no variable holds it.
:::

:::readable MojoGrimoire.Parse.iterates MojoGrimoire.Parse.passesOrigins
*Definition: pointers for type parameters.* A program that has type parameters and also
pointers, views or iterators outside the head of a loop may give a type parameter the type of one, which names an origin. Such
a program is read as one with compile-time code.
:::

```pins
MojoGrimoire.Parse.passesOrigins 9617175059316152848

MojoGrimoire.Parse.outsideHeldPointer 5738527258721383503

MojoGrimoire.Parse.hidesPointer 338704159605623448

MojoGrimoire.Parse.outsideAnyPointer 352343596786471559

MojoGrimoire.Parse.endShows 5150095364245875905

MojoGrimoire.Parse.TyEnv.pointerArgOutside 367295464006217905

MojoGrimoire.Parse.pointersOutside 1669207679301377082

MojoGrimoire.Parse.TyEnv.endsShow 10849347152514818278

MojoGrimoire.Parse.TyEnv.holdsAny 16883359241370946533

MojoGrimoire.Parse.TyEnv.pointerValueOutside 17422034798902874795

MojoGrimoire.Parse.TyEnv.pointerAssignOutside 8183964075930491939

MojoGrimoire.Parse.TyEnv.heldCopyOutside 54089943918223532

MojoGrimoire.Parse.TyEnv.pointerLookOutside 3603111633873370800

MojoGrimoire.Parse.TyEnv.pointerArgOutside 17539302743482346748

MojoGrimoire.Parse.iterates 10064015144121257765
```
