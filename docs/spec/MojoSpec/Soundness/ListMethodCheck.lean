import VersoManual
import MojoGrimoire.Soundness.ListMethodCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Types of scalar list methods" =>

:::moduleDocs
:::

Append takes an element of the list and returns `None`. Pop takes no argument or an `Int` index and gives one element.

:::readable MojoGrimoire.Soundness.fillLocReads MojoGrimoire.Soundness.genericLocsReads MojoGrimoire.Soundness.methodCall_listReads MojoGrimoire.Soundness.checkedListRootMethod MojoGrimoire.Soundness.checkedListMethodLocal
The location that an operand passes to a generic parameter only reads the frame. A valid method receiver of a list method that is no operator method and no slice is a named scalar list. It must be writable and, on a live path, initialized. The receiver, a list variable that is no reference, may change, and the typed operands preserve its binding.
:::

:::readable MojoGrimoire.Soundness.checkedAppend MojoGrimoire.Soundness.checkedPopLast MojoGrimoire.Soundness.checkedPopIndex MojoGrimoire.Soundness.checkedOpListPop MojoGrimoire.Soundness.checkedOpListMutation
The append and pop forms require their corresponding signatures and operands. An admitted method has the matching scalar list operation and result type.
The list-mutation result holds both for validation by reference and
for validation by value.
:::

```pins
MojoGrimoire.Soundness.fillLocReads 2343251599131019039

MojoGrimoire.Soundness.genericLocsReads 3946769706940241178

MojoGrimoire.Soundness.methodCall_listReads 10900267288139985040

MojoGrimoire.Soundness.checkedListRootMethod 2296133002046259898

MojoGrimoire.Soundness.checkedListMethodLocal 10390832275574402351

MojoGrimoire.Soundness.checkedAppend 10757632333213319624

MojoGrimoire.Soundness.checkedPopLast 13091643324167971924

MojoGrimoire.Soundness.checkedPopIndex 6938707805777132001

MojoGrimoire.Soundness.checkedOpListPop 9828527918022678876

MojoGrimoire.Soundness.checkedOpListMutation 11932140231708044318
```
