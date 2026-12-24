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

```pins
MojoGrimoire.Check.TextOp 14656509018146624773

MojoGrimoire.Check.textFunctionName 15263644382834800349

MojoGrimoire.Check.TextOp.ofMethod 9203240784673479481

MojoGrimoire.Check.TextOp.params 10469470838160812209

MojoGrimoire.Check.TextOp.raises 4518670104799982008

MojoGrimoire.Check.TextOp.onLiteral 11739981065087064134

MojoGrimoire.Check.TextOp.ofLiteral 12657811065068241405

MojoGrimoire.Check.lossyKeyword 9081350843924954086

MojoGrimoire.Check.TextOp.operand 12011418191934432377

MojoGrimoire.Check.TextOp.onlyView 3589435651446874684
```
