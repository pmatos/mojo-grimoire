import VersoManual
import MojoGrimoire.Soundness.StructValue
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Whole values of structs" =>

:::moduleDocs (fingerprint := "3934737698882532596")
:::

A whole value of a type is an `Int` or a `Bool` of that type, or a struct of the program with each of its declared fields, in the declared order, holding a whole value of the field's type. A whole value holds something and can be read all the way down. When no struct of the program has a `__deinit__`, destroying a whole value destroys its fields in order and changes nothing else. A path of fields of a struct type leads from a whole value to a whole value of the type it reaches.

:::readable MojoGrimoire.Soundness.NoDeinit (fingerprint := "10657658016755602137")
*Definition: a program with no destructor.* No struct of the program has a `__deinit__`.
:::

:::readable MojoGrimoire.Soundness.WholeValue MojoGrimoire.Soundness.WholeFields (fingerprint := "6776245730901879298")
*Definition: whole values.* A whole value of a type is a scalar of a scalar type, or a struct of the program whose fields have the declared names, in the declared order, each holding a whole value of its declared type.
:::

:::readable MojoGrimoire.Soundness.WholeValue.notEmpty MojoGrimoire.Soundness.WholeFields.notEmpty MojoGrimoire.Soundness.WholeValue.initialized MojoGrimoire.Soundness.WholeFields.initialized (fingerprint := "17464504624306458184")
A whole value holds something, so a conditional cleanup does not skip it, and every part of it can be read.
:::

:::readable MojoGrimoire.Soundness.WholeValue.toScalar MojoGrimoire.Soundness.findStruct_mem (fingerprint := "664424671983531507")
A whole value of a scalar type is a scalar. A struct found by name is one of the program's structs and has that name.
:::

:::readable MojoGrimoire.Soundness.destroyWhole MojoGrimoire.Soundness.destroyFields (fingerprint := "12951920385502936378")
In a program with no destructor, destroying a whole value, or its fields one by one, changes nothing, and may run out of fuel or depth.
:::

:::readable MojoGrimoire.Soundness.WholeFields.lookup MojoGrimoire.Soundness.FieldPath MojoGrimoire.Soundness.WholeValue.get (fingerprint := "16417965798608870072")
A declared field of whole fields holds a whole value of its declared type. A path of fields leads from a type to the type of its last field, each field declared by the struct of the type before it. Following such a path from a whole value reaches a whole value of the type it leads to.
:::

:::readable MojoGrimoire.Soundness.Value.get_append (fingerprint := "16693182503487322414")
Reading a part of a value along two paths in turn reads it along their concatenation.
:::
