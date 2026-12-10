import VersoManual
import MojoGrimoire.Soundness.StructReadCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Validating a read of a field" =>

:::moduleDocs (fingerprint := "16649481780151980824")
:::

A read of a field of a struct variable is typed from its variable outward, each field by its struct's declaration. Where ownership is validated, the part read must be initialized. Validation changes nothing, and the type it gives is the one the path of fields leads to.

:::readable MojoGrimoire.Soundness.typeOfPath MojoGrimoire.Soundness.FieldPath.snoc MojoGrimoire.Soundness.fieldPath_of_typeOf (fingerprint := "5778557822324286975")
*Definition: the type of a place of fields.* It is the type of the last field, each field looked up in the struct of the type before it. That type is the one its path of fields leads to.
:::

:::readable MojoGrimoire.Soundness.splitPlace_fields MojoGrimoire.Soundness.indicesOf_fields MojoGrimoire.Soundness.throughGetter_fields MojoGrimoire.Soundness.placeTy_fields (fingerprint := "2936756852005044848")
A place of fields starts from its variable, goes through no element and no getter, and has no index to check; its type is found with no change.
:::

:::readable MojoGrimoire.Soundness.requireInitReads MojoGrimoire.Soundness.CheckReads.ofRun (fingerprint := "17076837617781107369")
Requiring a part to be initialized either rejects or changes nothing. A step that succeeds with no change from every state with the same variables reads the state.
:::

:::readable MojoGrimoire.Soundness.readPlaceFields MojoGrimoire.Soundness.copyPlaceFields MojoGrimoire.Soundness.checkIndicesFields (fingerprint := "13856183940718149898")
Reading a place of fields of a variable that is no reference bound with `ref`, copying a scalar from one, and validating the indices of one, which it has none of, change nothing. A successful read or copy gives the type the path of fields leads to.
:::

:::readable MojoGrimoire.Soundness.findVarReads MojoGrimoire.Soundness.lookupReads MojoGrimoire.Soundness.placeTyReads MojoGrimoire.Soundness.shapeOfReads MojoGrimoire.Soundness.CheckReads.mapM (fingerprint := "9865266134710673062")
Finding a variable, looking one up, finding the type of any place and finding its shape change nothing. Neither does a list of such steps, taken in turn.
:::

:::readable MojoGrimoire.Soundness.subscriptsReads MojoGrimoire.Soundness.passedPlaceReads (fingerprint := "4200265347151021419")
Asking whether a place may be changed through, and finding where a place passed to a call is, change nothing.
:::

:::readable MojoGrimoire.Soundness.flowThrowReads MojoGrimoire.Soundness.requireUnchangedReads MojoGrimoire.Soundness.readPlaceReads (fingerprint := "16580866833423340769")
A requirement of flow validation either rejects or changes nothing. So requiring that no later change invalidated a place, and reading any place, change nothing.
:::
