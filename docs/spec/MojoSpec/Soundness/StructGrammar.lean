import VersoManual
import MojoGrimoire.Soundness.StructGrammar
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Field reads by their parts" =>

:::moduleDocs
:::

A field read names the variable it starts from and the fields it goes through. Its place has the steps of its fields, and its type by the struct declarations is the one its path of fields leads to.

:::readable MojoGrimoire.Soundness.constructSig
A construction returns a struct value. A fieldwise initializer takes one owned argument per field. An explicit initializer takes the arguments following its receiver. Neither form returns a reference.
:::

:::readable MojoGrimoire.Soundness.fieldSteps_of_root MojoGrimoire.Soundness.typeOfPath_of_pathTy
A place that starts from a variable through fields has the steps of those fields, and the type a place of fields has by its declarations is the type its path leads to.
:::

:::readable MojoGrimoire.Soundness.forwardPlace_parts
A place eligible for forwarding starts at a struct parameter and follows zero or more fields to a struct. The declarations determine its type.
:::

:::readable MojoGrimoire.Soundness.fieldRead_parts
A field read is a place of at least one field, whose variable is a struct parameter, whose type by the struct declarations is `Int` or `Bool`, and that is no variable.
:::

```pins
MojoGrimoire.Soundness.fieldSteps_of_root 10032801579393059143

MojoGrimoire.Soundness.typeOfPath_of_pathTy 11806895600580269903

MojoGrimoire.Soundness.fieldRead_parts 2118755020478601808

MojoGrimoire.Soundness.forwardPlace_parts 11331946312284385637

MojoGrimoire.Soundness.constructSig 7122407761788502170
```
