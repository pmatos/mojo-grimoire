import VersoManual
import MojoGrimoire.Soundness.StructReadCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Validating a read of a field" =>

:::moduleDocs
:::

A read of a field of a struct variable is typed from its variable outward, each field by its struct's declaration. Where ownership is validated, the part read must be initialized. Validation changes nothing, and the type it gives is the one the path of fields leads to.

:::readable MojoGrimoire.Soundness.typeOfPath MojoGrimoire.Soundness.FieldPath.snoc MojoGrimoire.Soundness.fieldPath_of_typeOf
*Definition: the type of a place of fields.* It is the type of the last field, each field looked up in the struct of the type before it. That type is the one its path of fields leads to.
:::

:::readable MojoGrimoire.Soundness.splitPlace_fields MojoGrimoire.Soundness.indicesOf_fields MojoGrimoire.Soundness.throughGetter_fields MojoGrimoire.Soundness.placeTy_fields
A place of fields starts from its variable, goes through no element and no getter, and has no index to check; its type is found with no change.
:::

:::readable MojoGrimoire.Soundness.requireInitReads MojoGrimoire.Soundness.CheckReads.ofRun
Requiring a part to be initialized either rejects or changes nothing. A step that succeeds with no change from every state with the same variables reads the state.
:::

:::readable MojoGrimoire.Soundness.readPlaceFields MojoGrimoire.Soundness.copyPlaceFields MojoGrimoire.Soundness.checkIndicesFields
Reading a place of fields of a variable that is no reference bound with `ref`, copying a scalar from one, and validating the indices of one, which it has none of, change nothing. A successful read or copy gives the type the path of fields leads to.
:::

:::readable MojoGrimoire.Soundness.findVarReads MojoGrimoire.Soundness.lookupReads MojoGrimoire.Soundness.placeTyReads MojoGrimoire.Soundness.shapeOfReads MojoGrimoire.Soundness.CheckReads.mapM
Finding a variable, looking one up, finding the type of any place and finding its shape change nothing. Neither does a list of such steps, taken in turn.
:::

:::readable MojoGrimoire.Soundness.subscriptsReads MojoGrimoire.Soundness.passedPlaceReads
Asking whether a place may be changed through, and finding where a place passed to a call is, change nothing.
:::

:::readable MojoGrimoire.Soundness.flowThrowReads MojoGrimoire.Soundness.requireUnchangedReads MojoGrimoire.Soundness.readPlaceReads
A requirement of flow validation either rejects or changes nothing. So requiring that no later change invalidated a place, and reading any place, change nothing.
:::

:::readable MojoGrimoire.Soundness.lackedReads
Validating a member used on a struct's name either rejects or changes nothing.
:::

```pins
MojoGrimoire.Soundness.typeOfPath 3275812069989554929

MojoGrimoire.Soundness.FieldPath.snoc 17988791940571103012

MojoGrimoire.Soundness.fieldPath_of_typeOf 637560250774051174

MojoGrimoire.Soundness.splitPlace_fields 1293913241546946267

MojoGrimoire.Soundness.indicesOf_fields 1948085859459757319

MojoGrimoire.Soundness.placeTy_fields 10686338490501161158

MojoGrimoire.Soundness.requireInitReads 14478081046768114657

MojoGrimoire.Soundness.CheckReads.ofRun 15234019272040840162

MojoGrimoire.Soundness.readPlaceFields 7088840195643207555

MojoGrimoire.Soundness.copyPlaceFields 12771051260177604133

MojoGrimoire.Soundness.checkIndicesFields 18235198586902967756

MojoGrimoire.Soundness.findVarReads 16867968608676980800

MojoGrimoire.Soundness.lookupReads 15933495102264970559

MojoGrimoire.Soundness.placeTyReads 6056271322470742790

MojoGrimoire.Soundness.shapeOfReads 14448307330947823931

MojoGrimoire.Soundness.CheckReads.mapM 11449045762490147844

MojoGrimoire.Soundness.subscriptsReads 11046130095870969104

MojoGrimoire.Soundness.passedPlaceReads 9251228898636706312

MojoGrimoire.Soundness.flowThrowReads 5532376460834613346

MojoGrimoire.Soundness.requireUnchangedReads 7193588259390106112

MojoGrimoire.Soundness.readPlaceReads 3261738103350986703

MojoGrimoire.Soundness.throughGetter_fields 17063750983753731461

MojoGrimoire.Soundness.lackedReads 10569674533555511762
```
