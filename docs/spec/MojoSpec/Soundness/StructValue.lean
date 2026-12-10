import VersoManual
import MojoGrimoire.Soundness.StructValue
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Whole values of structs" =>

:::moduleDocs
:::

A whole value of a type is an `Int` or a `Bool` of that type, or a struct of the program with each of its declared fields, in the declared order, holding a whole value of the field's type. A whole value holds something and can be read all the way down. A path of fields of a struct type leads from a whole value to a whole value of the type it reaches.

:::readable MojoGrimoire.Soundness.NoDeinit MojoGrimoire.Soundness.noDeinit_of
*Definition: a program with no destructor.* No struct of the program has a `__deinit__`. So it is when no struct declares a destructor.
:::

:::readable MojoGrimoire.Soundness.WholeValue MojoGrimoire.Soundness.WholeFields MojoGrimoire.Soundness.WholeValue.narrow MojoGrimoire.Soundness.WholeFields.narrow
*Definition: whole values.* A whole value of a type is a scalar of a scalar type, or a struct of the program whose fields have the declared names, in the declared order, each holding a whole value of its declared type.
:::

:::readable MojoGrimoire.Soundness.WholeValue.notEmpty MojoGrimoire.Soundness.WholeFields.notEmpty MojoGrimoire.Soundness.WholeValue.initialized MojoGrimoire.Soundness.WholeFields.initialized
A whole value holds something, so a conditional cleanup does not skip it, and every part of it can be read.
:::

:::readable MojoGrimoire.Soundness.ScalarValue.isScalar MojoGrimoire.Soundness.WholeValue.toScalar MojoGrimoire.Soundness.findStruct_mem
A scalar has the type `Int` or `Bool`, and a whole value of such a type is a scalar. A struct found by name is one of the program's structs and has that name.
:::

:::readable MojoGrimoire.Soundness.WholeFields.lookup MojoGrimoire.Soundness.FieldPath MojoGrimoire.Soundness.WholeValue.get
A declared field of whole fields holds a whole value of its declared type. A path of fields leads from a type to the type of its last field, each field declared by the struct of the type before it. Following such a path from a whole value reaches a whole value of the type it leads to.
:::

```pins
MojoGrimoire.Soundness.NoDeinit 10657658016755602137

MojoGrimoire.Soundness.noDeinit_of 2823858710118472633

MojoGrimoire.Soundness.WholeValue 731324176093742969

MojoGrimoire.Soundness.WholeFields 3479402590732451924

MojoGrimoire.Soundness.WholeValue.narrow 18177235660642027903

MojoGrimoire.Soundness.WholeFields.narrow 17052262392664524451

MojoGrimoire.Soundness.WholeValue.notEmpty 3490510063384057611

MojoGrimoire.Soundness.WholeFields.notEmpty 7260695329887148139

MojoGrimoire.Soundness.WholeValue.initialized 12632211273337423142

MojoGrimoire.Soundness.WholeFields.initialized 3069987602322321349

MojoGrimoire.Soundness.ScalarValue.isScalar 3052494478979865050

MojoGrimoire.Soundness.WholeValue.toScalar 10713959030128878796

MojoGrimoire.Soundness.findStruct_mem 6435706933545023260

MojoGrimoire.Soundness.WholeFields.lookup 15516761874691390596

MojoGrimoire.Soundness.FieldPath 8405575750846378937

MojoGrimoire.Soundness.WholeValue.get 11662296728077024741
```
