import VersoManual
import MojoGrimoire.Check.TextIters
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Parts of a text for an iterator" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.IterOp MojoGrimoire.Check.IterOp.method MojoGrimoire.Check.IterOp.ofMethod
*Definition: what an iterator asks a text.* An iterator over a text needs two things of the text that is left: its
first part, and the number of its parts. No program can write the names of these operations.
:::

:::readable MojoGrimoire.Check.IterOp.pieces MojoGrimoire.Check.IterOp.part MojoGrimoire.Check.IterOp.params
*Rule: the type of a part.* A part of `codepoints` is a `Codepoint` and one of `bytes` a `UInt8`. Any
other part is a view of the text, or a `StaticString` when the text never dies.
:::

```pins

MojoGrimoire.Check.IterOp 0

MojoGrimoire.Check.IterOp.method 0

MojoGrimoire.Check.IterOp.ofMethod 0

MojoGrimoire.Check.IterOp.pieces 0

MojoGrimoire.Check.IterOp.part 0

MojoGrimoire.Check.IterOp.params 0
```
