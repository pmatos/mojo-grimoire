import VersoManual
import MojoGrimoire.Core.MlirNames
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The names of inline MLIR: readable blocks" =>

:::moduleDocs
:::


:::readable MojoGrimoire.Core.mlirName MojoGrimoire.Core.isMlirName MojoGrimoire.Core.mlirNamed? MojoGrimoire.Core.mlirCallee MojoGrimoire.Core.mlirCallee? MojoGrimoire.Core.mlirTextCallee MojoGrimoire.Core.mlirAttributeName MojoGrimoire.Core.mlirAttributeName? MojoGrimoire.Core.attributeOf? MojoGrimoire.Core.mlirUncalled MojoGrimoire.Core.standsAsWritten
*Definition: the forms as calls.* Each form of inline MLIR is a call of a name that holds a blank, so that no
program can write it. An operation is a call of its own name. Its attributes come first, each a call too, and
then its operands. An operation that nothing calls has a mark in the place of its operands. The attributes
and texts are not evaluated.
:::

:::readable MojoGrimoire.Core.machineIndexName MojoGrimoire.Core.otherMlirName MojoGrimoire.Core.heldIndexName MojoGrimoire.Core.indexTy MojoGrimoire.Core.heldIndexTy
*Definition: the types.* `__mlir_type.index` is the type of indices. A variable of a loop over
indices has a type of its own that holds one. Every other type of MLIR is one type here, of which nothing
is said but that it is no index.
:::

:::readable MojoGrimoire.Core.indexValueName MojoGrimoire.Core.heldValueName MojoGrimoire.Core.mlirReaches MojoGrimoire.Core.standsApart
*Definition: the numbers of indices.* One function gives an index as an `Int`, and one gives the index that
the variable of a loop holds. A function and an index are the elements that a loop
does not give as values of their type.
:::

:::readable MojoGrimoire.Core.mlirTextName MojoGrimoire.Core.mlirJoined MojoGrimoire.Core.mlirEntriesName MojoGrimoire.Core.malformedMlir MojoGrimoire.Core.mlirValueOf MojoGrimoire.Core.mlirCopied MojoGrimoire.Core.mlirRebound MojoGrimoire.Core.mlirNoValue MojoGrimoire.Core.mlirMade MojoGrimoire.Core.mlirParameter MojoGrimoire.Core.mlirFailed MojoGrimoire.Core.mlirFolded MojoGrimoire.Core.mlirInlined MojoGrimoire.Core.mlirInlined?
*Definition: the parts of the forms.* These names stand for a text between backticks, constants joined
in brackets, constants by name in braces, `Int(mlir_value=i)`, a copy that may be one of an index,
`rebind[__mlir_type.index](x)`, and a call of the type itself. Others mark what is known of an operation:
that a parameter stands where a constant must, that it has no result, and that it is a constant.
:::

:::readable MojoGrimoire.Core.writtenInteger? MojoGrimoire.Core.writtenIndex? MojoGrimoire.Core.indexConstant
*Definition: a written index.* A constant index holds an integer that is written, cut to 64 bits.
:::

```pins
```
