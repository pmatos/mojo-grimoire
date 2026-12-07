import VersoManual
import MojoGrimoire.Soundness.ListIndexCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Validating an element of a list" =>

:::moduleDocs (fingerprint := "9083134861030382602")
:::

An element `xs[i]` of a list variable is valid when the index is valid at the type `Int` and the list is initialized where ownership is validated. Nothing is known of the value of the index.

:::readable MojoGrimoire.Soundness.indexState MojoGrimoire.Soundness.inIndexReads (fingerprint := "10072952078473224475")
An index is validated in the state of the place around it, with the strictness of an index about temporaries. When that changes nothing but the changes recorded, neither does validating the index in the state itself.
:::

:::readable MojoGrimoire.Soundness.listIndexReads MojoGrimoire.Soundness.elemIndicesReads (fingerprint := "16652708903595231583")
Validating an index of a list that is no literal of a list and no string changes nothing but the changes recorded, when validating it as an expression does not, and gives what that gives of an `Int`. So does validating the indices of an element of a list variable.
:::

:::readable MojoGrimoire.Soundness.ScalarAccess.notAlias (fingerprint := "5585989875931758494")
A local or a parameter of the fragment is no reference bound with `ref`.
:::

:::readable MojoGrimoire.Soundness.elemPlaceReads MojoGrimoire.Soundness.elemUse (fingerprint := "4604319046575615396")
Reading an element of a list variable, by reference or by value, changes nothing but the changes recorded. It gives the type of the elements, the initialization of the list where ownership is validated, and what validating the index gives of an `Int`.
:::

:::readable MojoGrimoire.Soundness.elemUnchanged (fingerprint := "13647531935506380460")
Requiring that no later change invalidates a place changes nothing.
:::
