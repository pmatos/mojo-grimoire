import VersoManual
import MojoGrimoire.Parse.IndexerSource
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Values that stand for an index: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.indexerSource MojoGrimoire.Parse.mlirSource MojoGrimoire.Parse.indexSource MojoGrimoire.Parse.afterBrackets MojoGrimoire.Parse.callsApplied MojoGrimoire.Parse.namesFunction MojoGrimoire.Parse.withIndexer
*Definition: `Indexer`.* A type that conforms to `Indexer` stands for an index: its
method `__mlir_index__` gives the index as the machine has it. `index(x)` gives this as an
`Int`, and so does `Int(mlir_value=i)` of such a machine index $`i`. An `Int` and the other
whole numbers conform too, and vectors. A program with inline MLIR or the name `mlir_value` also has the types of the variable of a loop over indices and of the other values of MLIR. The call may name the type of the index, as in
`index[Int](3)`, and `index[Int]` alone is that function as a value. A program that uses none of these names has none of the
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
MojoGrimoire.Parse.namesFunction 17178740775815197756

MojoGrimoire.Parse.indexerSource 3957946984729109148

MojoGrimoire.Parse.indexSource 16775001092720293766

MojoGrimoire.Parse.withIndexer 11238538875516430502

MojoGrimoire.Parse.indexedBy 2381949415863922809

MojoGrimoire.Parse.afterBrackets 2005181140166902566

MojoGrimoire.Parse.callsApplied 16587484908546583321

MojoGrimoire.Parse.mlirSource 12479282770641171085
```
