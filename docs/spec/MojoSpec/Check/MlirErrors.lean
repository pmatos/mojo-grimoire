import VersoManual
import MojoGrimoire.Check.MlirErrors
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The errors of inline MLIR: readable blocks" =>

:::moduleDocs
:::


:::readable MojoGrimoire.Check.MlirFault MojoGrimoire.Check.MlirFault.mark MojoGrimoire.Check.mlirError? MojoGrimoire.Check.mlirLate MojoGrimoire.Check.vectorIndex MojoGrimoire.Check.knownVectorIndex
*Rule: the errors of an operation.* An unknown attribute, one given twice, one without a
name, an operand given by name and an unknown operation are `unexpectedKeyword`. A `_type` that is no type, and an
operation where a constant must stand, are `valueAsType`. An operand or a `value` that is no index is `typeMismatch`.
Another number of operands is `arityMismatch`. An operand that cannot be copied is `implicitCopy`.
A call of `__mlir_type.index` is `noMatchingInit`, and so is `Int(mlir_value=x)` when $`x` is no
index. A member of an index is `unknownAttribute`. A vector of several lanes has no index.

What is wrong in the text of an operation with a constant in it and no `_type` is found only when its function has no other error.
:::

```pins
MojoGrimoire.Check.MlirFault 6027929967758459379

MojoGrimoire.Check.MlirFault.mark 17054619728430355668

MojoGrimoire.Check.mlirError? 14313948629199053227

MojoGrimoire.Check.mlirLate 17370387748865546731

MojoGrimoire.Check.vectorIndex 18309392161750485280

MojoGrimoire.Check.knownVectorIndex 1471745000519787368
```
