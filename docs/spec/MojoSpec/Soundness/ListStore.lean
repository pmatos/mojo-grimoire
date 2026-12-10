import VersoManual
import MojoGrimoire.Soundness.ListStore
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Changes to a scalar list cell" =>

:::moduleDocs (fingerprint := "4709189041255790022")
:::

A list change replaces the contents of its own root while retaining every other cell and the types of the elements.

:::readable MojoGrimoire.Soundness.readScalarValue MojoGrimoire.Soundness.ScalarValue.asInt MojoGrimoire.Soundness.appendRoot MojoGrimoire.Soundness.popLastRoot MojoGrimoire.Soundness.popIndexRoot MojoGrimoire.Soundness.writeListElem (fingerprint := "11322550096598565909")
A complete scalar read changes nothing, and an `Int`, from a variable or from a literal, gives its integer. Append extends the elements by one, storing a literal `Int` as an `Int`. Pop returns and removes the last element or the element at its index. An invalid index or an empty pop stops out of bounds. Writing one element keeps all others.
:::

:::readable MojoGrimoire.Soundness.setVar_found_self MojoGrimoire.Soundness.ScalarCell.replaceList MojoGrimoire.Soundness.ScalarCell.list_owned MojoGrimoire.Soundness.ScalarFrame.writeSame (fingerprint := "12129818590576624492")
A variable whose cell holds a list is owned, since the cell of a variable the function does not own holds a scalar, so it shares its cell with no other variable that is no reference. An element change retains the name and type of the receiver and the surrounding local bindings.
:::
