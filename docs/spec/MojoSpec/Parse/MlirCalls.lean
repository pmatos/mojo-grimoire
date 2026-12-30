import VersoManual
import MojoGrimoire.Parse.MlirCalls
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Inference of operations: readable blocks" =>

:::moduleDocs
:::


:::readable MojoGrimoire.Parse.mlirPasted MojoGrimoire.Parse.indexResultTypes MojoGrimoire.Parse.resultType? MojoGrimoire.Parse.firstTwice MojoGrimoire.Parse.mlirArgument MojoGrimoire.Parse.mlirFault MojoGrimoire.Parse.operandFault? MojoGrimoire.Parse.firstFault
*Rule: the order of the errors of an operation.* First comes an attribute that is given twice, then the first error in
an attribute, then the first of an operand, from the left. An operand is wrong by itself when it is given
by name, has an error, is a variable that cannot be copied, or is no value that fits in registers. An
error takes in only what stands before it.
:::

:::readable MojoGrimoire.Parse.propertyValue? MojoGrimoire.Parse.mlirOperationCall MojoGrimoire.Parse.mlirIndexCall MojoGrimoire.Parse.foldedCall
*Rule: an operation has the type `__mlir_type.index`.* After the errors above come, in this order: a
`_type` that is no type; an unknown operation; a `value` that is no constant index, unless a `_type` is given; an attribute that
the operation does not have; the number of operands; a `value` of another type; an operand that is no
index; and a `_type` that is not `__mlir_type.index`. With a `_type`, a `value` that is no constant counts as
missing. An operation that nothing calls has a type of its own.

The operands are read from left to right, each before the next is evaluated.
:::

:::readable MojoGrimoire.Parse.mlirTextCall
*Rule: an operation as a text.* The names in it are read as operands are, from the left, and then `_type`. The rest of the
text comes last. A constant or a parameter in brackets stands in the text as `3 : index`: it gives `index.constant` its
number and is no operand. With one in the text and no `_type`, the result has the type `None`.
:::

:::readable MojoGrimoire.Parse.indexAsInt MojoGrimoire.Parse.mlirCall?
*Rule: the other forms.* `Int(mlir_value=i)` takes an index and nothing else. `rebind[__mlir_type.index](x)` gives the
index that the variable of a loop holds. An index has no `copy`.
:::

```pins
```
