import VersoManual
import MojoGrimoire.Soundness.InitializerValue
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The receiver of an initializer" =>

:::moduleDocs
:::

An initializer starts with a blank receiver and assigns its fields one by one. While it does, the receiver keeps the layout of its struct: each struct with fields inside it has a slot for each field, whether or not the field holds a value yet.

:::readable MojoGrimoire.Soundness.InitializerValue MojoGrimoire.Soundness.InitializerFields
*Definition: values under construction.* A value under construction of a type is `uninit` at a type that is not a struct, `uninit` for a struct with no fields, a scalar of the type, or a struct of the program whose fields have the declared names, in the declared order, each a value under construction of its declared type.
:::

:::readable MojoGrimoire.Soundness.WholeValue.initializerValue MojoGrimoire.Soundness.WholeFields.initializerFields MojoGrimoire.Soundness.InitializerFields.names
A whole value is a value under construction. Fields under construction have the declared names in the declared order.
:::

:::readable MojoGrimoire.Soundness.preserveOtherFields MojoGrimoire.Soundness.InitializerFields.modify MojoGrimoire.Soundness.InitializerValue.setField
When the declared fields have distinct names, replacing a declared field of fields under construction by a value under construction of its type keeps the fields under construction, and changes no other field; replacing a field that is not there changes nothing. When the fields of each struct have distinct names, writing a whole value at a path of fields of a value under construction succeeds, even where the part it replaces is blank, and leaves a value under construction of the same type.
:::

:::readable MojoGrimoire.Soundness.InitializerValue.writeField MojoGrimoire.Soundness.InitializerValue.writeField_of_check
Writing a whole value at a declared path of a cell under construction takes a step, puts the value at that place, keeps the cell under construction, and spares every part apart from the place. Each program that is accepted has fields with distinct names, so it holds there.
:::

:::readable MojoGrimoire.Soundness.BlankExecution MojoGrimoire.Soundness.initializeBlankFields MojoGrimoire.Soundness.blankOfInitializer MojoGrimoire.Soundness.InitializerFields.sameEmpty
*Definition: making blanks.* Making the blank of a type leaves the store as it is and gives an empty value under construction of the type. It does so for every type whose struct is declared, when every field of a struct type names a struct of the program, and so for the declared fields of a struct, one after the other. Fields under construction have no fields exactly when their declarations have none.
:::

:::readable MojoGrimoire.Soundness.emptyStructInitializer MojoGrimoire.Soundness.allocateInitializer MojoGrimoire.Soundness.allocateInitializer_of_check
The receiver of an initializer starts as the struct with the blank of each field, a value under construction of its type, which holds nothing unless the struct has no fields. It is put in a new cell, past every cell of the store, and the old cells are spared. In an accepted program every field of a struct type names a struct of the program, so this holds of each of its structs.
:::

:::readable MojoGrimoire.Soundness.bindOutReceiver
Binding the receiver `out self` binds it to the receiver's cell, owned by the caller, after binding the other parameters. It reads nothing and leaves the store as binding the other parameters leaves it.
:::

```pins
MojoGrimoire.Soundness.InitializerValue 8123493177062937793

MojoGrimoire.Soundness.InitializerFields 5991509214464060683

MojoGrimoire.Soundness.WholeValue.initializerValue 9526779461038593382

MojoGrimoire.Soundness.WholeFields.initializerFields 4968196941751599880

MojoGrimoire.Soundness.InitializerFields.names 17625012458655090505

MojoGrimoire.Soundness.preserveOtherFields 6100915419803867552

MojoGrimoire.Soundness.InitializerFields.modify 1458789744931313841

MojoGrimoire.Soundness.InitializerValue.setField 553752158230106380

MojoGrimoire.Soundness.InitializerValue.writeField 14643644557935980182

MojoGrimoire.Soundness.InitializerValue.writeField_of_check 14032753845694968711

MojoGrimoire.Soundness.BlankExecution 8600008966402601928

MojoGrimoire.Soundness.initializeBlankFields 17026139126596007019

MojoGrimoire.Soundness.blankOfInitializer 16244779513095617957

MojoGrimoire.Soundness.InitializerFields.sameEmpty 3275192502143432108

MojoGrimoire.Soundness.emptyStructInitializer 10326965499337865595

MojoGrimoire.Soundness.allocateInitializer 3735658871078253846

MojoGrimoire.Soundness.allocateInitializer_of_check 18408935561807621625

MojoGrimoire.Soundness.bindOutReceiver 172105610394557032
```
