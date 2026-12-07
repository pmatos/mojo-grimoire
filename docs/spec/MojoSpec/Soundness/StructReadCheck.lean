import VersoManual
import MojoGrimoire.Soundness.StructReadCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Validating a read of a field" =>

:::moduleDocs (fingerprint := "10310414078452936114")
:::

A read of a field of a struct variable is typed from its variable outward, each field by its struct's declaration. Where ownership is validated, the part read must be initialized. Validation changes nothing, and the type it gives is the one the path of fields leads to.

:::readable MojoGrimoire.Soundness.typeOfPath MojoGrimoire.Soundness.FieldPath.snoc MojoGrimoire.Soundness.fieldPath_of_typeOf (fingerprint := "5778557822324286975")
*Definition: the type of a place of fields.* It is the type of the last field, each field looked up in the struct of the type before it. That type is the one its path of fields leads to.
:::

:::readable MojoGrimoire.Soundness.splitPlace_fields MojoGrimoire.Soundness.indicesOf_fields MojoGrimoire.Soundness.placeTy_fields (fingerprint := "14395749271402757119")
A place of fields starts from its variable, goes through no element, and has no index to check; its type is found with no change.
:::

:::readable MojoGrimoire.Soundness.requireInitReads MojoGrimoire.Soundness.CheckReads.ofRun (fingerprint := "15806212566473292777")
Requiring a part to be initialized either rejects or changes nothing. A step that succeeds with no change from every state with the same variables reads the state.
:::

:::readable MojoGrimoire.Soundness.fieldReadReads (fingerprint := "2961510400433176724")
Validating a read of a field of a variable that is no reference bound with `ref`, by value or by reference, changes nothing, and success gives the type the path of fields leads to.
:::
