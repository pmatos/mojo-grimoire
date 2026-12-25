import VersoManual
import MojoGrimoire.Core.SpreadLanes
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Numbers with gaps between them" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.spreadMoves MojoGrimoire.Core.plainMethod MojoGrimoire.Core.isSpreadMove MojoGrimoire.Core.spreadKeywords MojoGrimoire.Core.pointerKeywords?
*Definition: the methods.* Let $`p` point to a number of the type $`T`.

- `p.unsafe_strided_load[width=n](stride)` is the vector of the $`n` numbers at $`p, p + s, p + 2s, \dots` for the
  stride $`s`, which may be 0 or negative.
- `p.unsafe_strided_store(val, stride)` writes the lanes of `val` to these places.
- `p.unsafe_gather(offset, mask, default)` is the vector of the numbers at $`p + k_i`, where $`k_i` are the lanes of
  `offset`.
- `p.unsafe_scatter(offset, val, mask)` writes the lane $`i` of `val` to $`p + k_i`.

An argument may be given by the name of its parameter. A mask and a default value may be left out.
:::

:::readable MojoGrimoire.Core.SpreadMove MojoGrimoire.Core.SpreadMove.name MojoGrimoire.Core.spreadMove? MojoGrimoire.Core.SpreadMove.paramTy MojoGrimoire.Core.SpreadMove.writes
*Rule: the types of the arguments.* The stride is an `Int`. The offsets are a vector of integers of any type, and the
mask is a vector of `Bool`. Both have as many lanes as the vector that moves, whose lanes have the type $`T`.
:::

```pins

MojoGrimoire.Core.spreadMoves 10622573888892770821

MojoGrimoire.Core.plainMethod 5675671610986793622

MojoGrimoire.Core.isSpreadMove 3667180460953572606

MojoGrimoire.Core.spreadKeywords 11090772412347279192

MojoGrimoire.Core.pointerKeywords? 1909973526379303308

MojoGrimoire.Core.SpreadMove 761197684748679095

MojoGrimoire.Core.SpreadMove.name 6684374456800164271

MojoGrimoire.Core.spreadMove? 17493139594700628374

MojoGrimoire.Core.SpreadMove.paramTy 4592991569388962494

MojoGrimoire.Core.SpreadMove.writes 10088495839785494984
```
