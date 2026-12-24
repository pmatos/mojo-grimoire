import VersoManual
import MojoGrimoire.Parse.Term
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Parse.Term`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "What a postfix chain reads: readable blocks" =>

:::moduleDocs
:::

A postfix chain has read a place or an expression so far. The next field,
index, transfer or bracket reads from the place that it stands for.

:::readable MojoGrimoire.Parse.Term MojoGrimoire.Parse.Term.toExpr
*Definition: terms.* A postfix chain is a place when it reads fields
or indices of a name or of a call that returns a reference. A
place used where an expression is expected is read as a value.
:::

:::readable MojoGrimoire.Parse.Term.asPlace
*Definition: the place a postfix form reads.* A field, an index or a
transfer reads from a place. After a call or a quoted literal, it reads
from the location that the value names, and so does a field or a method
after an operator expression in parentheses, and after the call of a struct with
arguments in brackets, `V[Int, _](x).f()`. Any other value has none,
and the program is outside the subset.
:::

:::readable MojoGrimoire.Parse.atListField
*Definition: a field of `List`.* After the prelude name `List`, a field is next when
`.` and a name $`a` follow, and either `List` has no attribute $`a`, or $`a`
is a member of `List` that `=` or an augmented assignment follows.
:::

:::readable MojoGrimoire.Parse.appliedCallee
*Rule: brackets after a member.* The brackets in $`p.m[\mathit{args}](e^*)` hold
arguments of the method $`m` where the arguments read as such. When no call follows,
as in $`p.m[i, j]`, they hold the indices of an element of the field $`m`.
:::

```pins
MojoGrimoire.Parse.Term 12320195242334126305

MojoGrimoire.Parse.Term.toExpr 14255258425248099652

MojoGrimoire.Parse.Term.asPlace 4216867940356881441

MojoGrimoire.Parse.atListField 15062524428773369965

MojoGrimoire.Parse.appliedCallee 3395105416270465912
```
