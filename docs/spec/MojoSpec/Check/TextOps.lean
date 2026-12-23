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

MojoGrimoire.Check.textFunctionName 15263644382834800349

MojoGrimoire.Check.TextOp.ofMethod 11728210378287310678

MojoGrimoire.Check.TextOp.params 17425319511636049238

MojoGrimoire.Check.TextOp.raises 9433265765460195311

MojoGrimoire.Check.TextOp.onLiteral 17996444609714569376

MojoGrimoire.Check.TextOp.ofLiteral 12657811065068241405
```
