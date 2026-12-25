import VersoManual
import MojoGrimoire.Check.TextPieces
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Operations that cut a text" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.PieceOp MojoGrimoire.Check.splitMethod MojoGrimoire.Check.loopedPieces MojoGrimoire.Check.givesParts MojoGrimoire.Check.textLoop MojoGrimoire.Check.PieceOp.ofMethod
*Definition: operations that give the parts of a text.* `split` takes a separator, a limit
of the cuts, both or neither. `splitlines` gives the lines. A loop over a text visits
its grapheme clusters, and one over `t.codepoint_slices()`, `t.graphemes()`,
`t.codepoints()` or `t.bytes()` the parts that the name says. The names that end in
`_reversed` give the last part first. `t.grapheme_indices()` gives each cluster with its position.
:::

:::readable MojoGrimoire.Check.lastingMark MojoGrimoire.Check.PieceOp.params MojoGrimoire.Check.PieceOp.part
*Rule: their types.* A part of a text is a `StringSpan` whose origin is the content of the
text. A part of a literal or of a `StaticString` is a `StaticString`, which refers to
no variable. `codepoints` gives values of `Codepoint` and `bytes` values of `UInt8`,
which hold no reference to the text.
:::

```pins

MojoGrimoire.Check.PieceOp 14333235179691488376

MojoGrimoire.Check.splitMethod 12856980512709681016

MojoGrimoire.Check.loopedPieces 18054850363660731914

MojoGrimoire.Check.givesParts 11072309449866424514

MojoGrimoire.Check.textLoop 13377052942948876644

MojoGrimoire.Check.PieceOp.ofMethod 5855540509150452530

MojoGrimoire.Check.lastingMark 12677730007849347255

MojoGrimoire.Check.PieceOp.params 11325544494505965846

MojoGrimoire.Check.PieceOp.part 5560787287106920248
```
