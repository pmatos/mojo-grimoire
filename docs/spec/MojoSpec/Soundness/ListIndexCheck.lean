import VersoManual
import MojoGrimoire.Soundness.ListIndexCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Validating an element of a list" =>

:::moduleDocs (fingerprint := "18084063203170722695")
:::

A valid element `xs[i]` of a list variable of `Int`s or `Bool`s has the type of the list's elements, an index that is a valid `Int`, and, where ownership is validated, an initialized list. These facts follow from validating it in the type and flow phases, with not every check on; nothing is known of the value of the index.

:::readable MojoGrimoire.Soundness.inIndexReads (fingerprint := "2600794352991259828")
An index is validated in the state of an index. When that changes nothing but the changes recorded, neither does validating the index in the state itself.
:::

:::readable MojoGrimoire.Soundness.listIndexReads MojoGrimoire.Soundness.elemIndicesReads (fingerprint := "9130339509340785148")
Validating an index of a list that is no literal of a list and no string changes nothing but the changes recorded, when validating it as an expression does not, and gives what that gives of an `Int`. So does validating the indices of an element of a list variable, in the type and flow phases with not every check on.
:::

:::readable MojoGrimoire.Soundness.ScalarAccess.notAlias (fingerprint := "5585989875931758494")
A local or a parameter of the fragment is no reference bound with `ref`.
:::

:::readable MojoGrimoire.Soundness.elemPlaceReads MojoGrimoire.Soundness.elemUse (fingerprint := "9545818337990644142")
Reading an element of a list variable held as a local or a parameter of the fragment changes nothing but the changes recorded, and gives the type of the elements and the initialization of the list where ownership is validated. For a list of `Int`s or `Bool`s, in the type and flow phases with not every check on, so does validating the element, by reference or by value, when the index is no literal of a list and no string and validating it as an expression changes nothing but the changes recorded; it also gives what validating the index gives of an `Int`.
:::

:::readable MojoGrimoire.Soundness.CheckReads.ofReadOnly (fingerprint := "6672737485255355118")
A validation that leaves the state as it was changes nothing but the changes recorded.
:::

:::readable MojoGrimoire.Soundness.missingIndexReads MojoGrimoire.Soundness.elemMissingReads MojoGrimoire.Soundness.checkedListElement (fingerprint := "16876623185455439814")
A successful element read requires the list variable to be in scope and its index to give an integer. It gives the scalar type of the list's elements. Index expressions can be nested and may record changes to scalars without altering the variable state.
:::
