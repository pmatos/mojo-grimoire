import VersoManual
import MojoGrimoire.Soundness.ListMethodCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Types of scalar list methods" =>

:::moduleDocs
:::

Append takes an element of the list and returns `None`. Pop takes no argument or an `Int` index and gives one element.

:::readable MojoGrimoire.Soundness.methodCall_listReads MojoGrimoire.Soundness.checkedListRootMethod MojoGrimoire.Soundness.checkedListMethodLocal
A valid method receiver of a list method that is no operator method is a named scalar list. On a live path it is initialized. The receiver may change, and the typed operands preserve its binding.
:::

:::readable MojoGrimoire.Soundness.checkedAppend MojoGrimoire.Soundness.checkedPopLast MojoGrimoire.Soundness.checkedPopIndex MojoGrimoire.Soundness.checkedOpListPop MojoGrimoire.Soundness.checkedOpListMutation
The append and pop forms require their corresponding signatures and operands. An admitted method has the matching scalar list operation and result type.
:::

```pins
MojoGrimoire.Soundness.methodCall_listReads 5430190029145604480

MojoGrimoire.Soundness.checkedListRootMethod 17237901072955713876

MojoGrimoire.Soundness.checkedListMethodLocal 12756205060997296155

MojoGrimoire.Soundness.checkedAppend 4768307722066598725

MojoGrimoire.Soundness.checkedPopLast 9656150756702390673

MojoGrimoire.Soundness.checkedPopIndex 13827570015898948388

MojoGrimoire.Soundness.checkedOpListPop 4228464099814352548

MojoGrimoire.Soundness.checkedOpListMutation 17859745894747001986
```
