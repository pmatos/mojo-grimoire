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

```pins
MojoGrimoire.Check.TextOp 8590014114780309521

MojoGrimoire.Check.textFunctionName 6247184364082115649

MojoGrimoire.Check.TextOp.ofMethod 3021573392861088001

MojoGrimoire.Check.TextOp.params 10242403822551985152

MojoGrimoire.Check.TextOp.raises 9637446469600879916

MojoGrimoire.Check.TextOp.onLiteral 11848509935798318576

MojoGrimoire.Check.TextOp.ofLiteral 13899239409814948319
```
