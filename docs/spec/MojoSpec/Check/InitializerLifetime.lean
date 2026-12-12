import VersoManual
import MojoGrimoire.Check.InitializerLifetime
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Ending the receiver’s lifetime during initialization" =>

:::moduleDocs
:::

When an initializer returns a value in place of `self`, the lifetime of the old receiver must be allowed to end. Consider a receiver with two fields. Immediately after the first field is filled, the second is still uninitialized. A return that replaces the receiver at that point would discard a partly built value.

:::readable MojoGrimoire.Check.ReceiverMayEnd MojoGrimoire.Check.receiverAssigned
The lifetime rule applies from the root of the receiver. An assignment initializes its destination and records that it may hold a value. It clears moves at or below the destination and marks the parts built from their fields. Once the assignment completes the original receiver, the root ceases to be marked as a piece.
:::

:::readable MojoGrimoire.Check.DeclaredPath.valid MojoGrimoire.Check.assigned_linked
Each step of a declared path names a field of the type reached so far. In a valid program an assignment along such a path preserves the links between the receiver’s marks.
:::

:::readable MojoGrimoire.Check.assigned_complete
If the marks were linked before the assignment and the receiver’s lifetime may end immediately afterwards, every part is initialized. A part at or above the destination may now hold a value. Any remaining uninitialized part lies outside the destination and cannot contain that held part. Together they would prevent the lifetime from ending.
:::

:::readable MojoGrimoire.Check.partsWithin_root MojoGrimoire.Check.receiverMayEnd_of_part
Viewing a list of disjoint parts from the root leaves the list unchanged. If the root occurs, it is the only part in the list. For a receiver with linked marks this applies both to the uninitialized parts and to the parts that may hold a value. Thus a reachable replacement permitted by the end rule at the root may end the receiver’s lifetime.
:::

```pins
MojoGrimoire.Check.ReceiverMayEnd 5465779398177159834

MojoGrimoire.Check.receiverAssigned 1032193186728954178

MojoGrimoire.Check.DeclaredPath.valid 2049329555166933216

MojoGrimoire.Check.assigned_linked 15772184307891967423

MojoGrimoire.Check.assigned_complete 10837780126235307721

MojoGrimoire.Check.partsWithin_root 2786939413635806585

MojoGrimoire.Check.receiverMayEnd_of_part 5770055663772351438
```
