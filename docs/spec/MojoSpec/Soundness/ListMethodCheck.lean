import VersoManual
import MojoGrimoire.Soundness.ListMethodCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Types of scalar list methods" =>

:::moduleDocs (fingerprint := "1646982903748641659")
:::

Append takes an element of the list and returns `None`. Pop takes no argument or an `Int` index and gives one element.

:::readable MojoGrimoire.Soundness.methodCall_listReads MojoGrimoire.Soundness.checkedListRootMethod MojoGrimoire.Soundness.checkedListMethodLocal (fingerprint := "5937559454415053484")
A valid method receiver of a list method that is no operator method is a named scalar list. On a live path it is initialized. The receiver, a list variable that is no reference, may change, and the typed operands preserve its binding.
:::

:::readable MojoGrimoire.Soundness.checkedAppend MojoGrimoire.Soundness.checkedPopLast MojoGrimoire.Soundness.checkedPopIndex MojoGrimoire.Soundness.checkedOpListPop MojoGrimoire.Soundness.checkedOpListMutation (fingerprint := "9683514143949231076")
The append and pop forms require their corresponding signatures and operands. An admitted method has the matching scalar list operation and result type.
:::
