import VersoManual
import MojoGrimoire.Parse.IndexerSource
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Values that stand for an index: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.machineIndexName MojoGrimoire.Parse.indexerSource MojoGrimoire.Parse.indexSource MojoGrimoire.Parse.machineIndexCall MojoGrimoire.Parse.withIndexer
*Definition: `Indexer`.* A type that conforms to `Indexer` stands for an index: its
method `__mlir_index__` gives the index as the machine has it. `index(x)` gives this as an
`Int`, and so does `Int(mlir_value=i)` of such a machine index $`i`. An `Int` and the other
whole numbers conform too. A program that uses none of these names has none of the
declarations.
:::

:::readable MojoGrimoire.Parse.indexedBy
*Rule: an index of a type of the program.* Where a list, an array, a view, a text or
`range` needs an index, a value of a type that conforms to `Indexer` may stand. The
conversion is a call of `__mlir_index__`. A list, an array and a view call it twice, the
first time for the test of the bounds; a text and `range` call it once. A type that has the
method and not the trait does not fit, and a floating-point number does not either.
:::

```pins
MojoGrimoire.Parse.machineIndexName 0

MojoGrimoire.Parse.indexerSource 0

MojoGrimoire.Parse.indexSource 0

MojoGrimoire.Parse.machineIndexCall 0

MojoGrimoire.Parse.withIndexer 0

MojoGrimoire.Parse.indexedBy 0
```
