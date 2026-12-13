import VersoManual
import MojoGrimoire.Soundness.StructConstruct
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Building a struct from its fields" =>

:::moduleDocs
:::

A construction `S(args)` of a struct that is `@fieldwise_init` and declares no `__init__` evaluates its arguments left to right, each from the store the one before it leaves, then reads each, and builds the struct from the values read, one per field, in the order of the fields. What holds of the caller's store, and of an evaluated argument, is a parameter of these results; each must survive a store that overwrites the scalars of the caller's variables, as a call in a later argument may.

:::readable MojoGrimoire.Soundness.operandsRun
Calls in later arguments may overwrite permitted fields. Evaluating arguments as operands, left to right, gives one operand per argument, each meeting its property at its type in the store that the last argument leaves.
:::

:::readable MojoGrimoire.Soundness.zip_map_zip MojoGrimoire.Soundness.wholeFields_zip MojoGrimoire.Soundness.wholeFields_zip_narrow
What holds of each operand at its field's type holds of the value read from it at the field. Values that are whole at their fields' types make whole fields.
:::

:::readable MojoGrimoire.Soundness.readFieldValues
Once all arguments have been evaluated, suppose each operand reads as a whole value of its field’s type. Reading them in order of rank and narrowing each value yields a whole struct. These reads preserve the machine even when evaluating the arguments changed it.
:::

:::readable MojoGrimoire.Soundness.evalConstruct
A construction whose arguments each run to an operand that reads as a whole value of its field's type gives a whole value of the struct, and overwrites only what its arguments overwrite.
:::

:::readable MojoGrimoire.Soundness.constructResult MojoGrimoire.Soundness.constructOperand
A call used as a result gives what the call itself gives. If a call returns a value and no getter delays the read, the operand supplies that value immediately. A construction meets both conditions. A call returning a reference can instead leave a location to read later.
:::

:::readable MojoGrimoire.Soundness.prepareConstruct
A construction passed to a `read` parameter of a struct type that is not used by value is evaluated into a temporary: a new cell at the end of the store, holding its value, passed to the parameter.
:::

```pins
MojoGrimoire.Soundness.operandsRun 9505147475089047403

MojoGrimoire.Soundness.zip_map_zip 14581292082241647104

MojoGrimoire.Soundness.wholeFields_zip 14416351451809913276

MojoGrimoire.Soundness.wholeFields_zip_narrow 1232441099335029240

MojoGrimoire.Soundness.readFieldValues 7548898954638418730

MojoGrimoire.Soundness.evalConstruct 18105993538678409133

MojoGrimoire.Soundness.constructResult 10613256484984223411

MojoGrimoire.Soundness.constructOperand 8550508882346801269

MojoGrimoire.Soundness.prepareConstruct 1494697963419810995
```
