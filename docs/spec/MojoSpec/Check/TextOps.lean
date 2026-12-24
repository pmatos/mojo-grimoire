import VersoManual
import MojoGrimoire.Check.TextOps
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Operations that read a text" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.TextOp MojoGrimoire.Check.textFunctionName MojoGrimoire.Check.TextOp.ofMethod MojoGrimoire.Check.TextOp.params
*Definition: operations that read a text.* Each borrows the text and gives a value
that does not depend on it afterwards.

- `t.find(u, i)` and `t.rfind(u, i)` give an `Optional[Int]`, empty when $`u` is
  not found. `t.__contains__(u)` says whether it is.
- `t.is_ascii_whitespace()` and `t.is_ascii_printable()` give a `Bool`.
- `t.count_graphemes()` gives the number of clusters.
- `ord(t)`, `ascii(t)`, `atol(t, b)` and `atof(t)` are such operations too, with
  the text as their first argument.
:::

:::readable MojoGrimoire.Check.TextOp.raises MojoGrimoire.Check.TextOp.onLiteral MojoGrimoire.Check.TextOp.ofLiteral
*Rule: operations on a literal.* `ord` of a literal cannot raise, and of any other
text it can. A number read from a text can always raise, whatever the
text. A literal has `find` and `rfind`, but looks only for another literal, so a
`String` argument is `typeMismatch`. It lacks the other methods, which are then
`unknownAttribute`.
:::

:::readable MojoGrimoire.Check.lossyKeyword MojoGrimoire.Check.TextOp.operand MojoGrimoire.Check.TextOp.onlyView
*Operations with another operand.* The conversion of bytes to a text reads a view of
bytes, not a text. `String(from_utf8_lossy=b)` takes any bytes. Only a view has `isnewline` and `is_codepoint_boundary`, so a `String`
with such a call is `unknownAttribute`.
:::

:::readable MojoGrimoire.Check.TextChange MojoGrimoire.Check.TextChange.ofMethod MojoGrimoire.Check.TextChange.param
*Definition: operations that change a text.* `s.append(c)` adds the character $`c` at the end of the text, and
`s.reserve_bytes(n)` asks for room for $`n` bytes, which no program can see. Both need a text that may
change, and end every view of it.
:::

```pins
MojoGrimoire.Check.TextOp 16958404376280061030

MojoGrimoire.Check.textFunctionName 15263644382834800349

MojoGrimoire.Check.TextOp.ofMethod 2513289045953667155

MojoGrimoire.Check.TextOp.params 3428213667902231861

MojoGrimoire.Check.TextOp.raises 4518670104799982008

MojoGrimoire.Check.TextOp.onLiteral 1959897838513524072

MojoGrimoire.Check.TextOp.ofLiteral 12657811065068241405

MojoGrimoire.Check.lossyKeyword 9081350843924954086

MojoGrimoire.Check.TextOp.operand 6470807758725386143

MojoGrimoire.Check.TextOp.onlyView 3589435651446874684

MojoGrimoire.Check.TextChange 2898310536279190244

MojoGrimoire.Check.TextChange.ofMethod 17752786940155130901

MojoGrimoire.Check.TextChange.param 8694815527340952068
```
