import VersoManual
import MojoGrimoire.Core.FoldedIndices
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Operations that are constants: readable blocks" =>

:::moduleDocs
:::


:::readable MojoGrimoire.Core.foldedResult?
*Rule: when an operation on constants is a constant.* An operation is a constant where it is written when
indices of 32 bits and of 64 bits agree on it: the results have the same lowest 32 bits. Sums,
differences, products and operations bit by bit always agree. A quotient, a remainder, a maximum and a minimum
do when the operands are small. A shift by 32 or more never does. An operation that is no constant
is computed like one on operands that are not constants, and may have no result then.
:::

:::readable MojoGrimoire.Core.writtenResult? MojoGrimoire.Core.writtenAs? MojoGrimoire.Core.writtenNumber? MojoGrimoire.Core.foldedIndex? MojoGrimoire.Core.writtenSum?
*Definition: numbers that are written.* The operands may be indices of numbers that are written:
literals, `Int(3)`, `UInt8(3)`, and `Int(mlir_value=i)` of a constant $`i`, with the operators `+`, `-`, `*`, `&`, `|`, `^`,
`<<`, `>>` and `~`. `//`, `%` and `**` are calls unless both operands are literals, and so is a
conversion of a number that has another type already.

*Rule: folding.* A constant index is one written in `__mlir_attr`, the index of a number that is
written, an `index.constant` of one of these, or an operation on constants that is a constant. A product
with a constant zero on its right is one too, whatever stands on the left. A constant with a name does not count.
:::

```pins
MojoGrimoire.Core.foldedResult? 18027154746508572143

MojoGrimoire.Core.writtenResult? 18324132051868207089

MojoGrimoire.Core.writtenAs? 2640620851489481944

MojoGrimoire.Core.writtenNumber? 1243899143505533263

MojoGrimoire.Core.writtenSum? 11761677691417204959

MojoGrimoire.Core.foldedIndex? 16607008490677501803
```
