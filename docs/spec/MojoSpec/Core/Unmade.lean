import VersoManual
import MojoGrimoire.Core.Unmade
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Core.Unmade`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Values of a variable that dies at once: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.unmadeOf MojoGrimoire.Core.unreadOf MojoGrimoire.Core.Expr.unmade? MojoGrimoire.Core.Stmt.unmade?
*Definition: a copy that is not made.* A declaration or an assignment that
copies a value into a variable that dies at once, or into a field that is
assigned again before anything reads it, is written `unmadeOf y e`. When $`e` is
`T(copy=x)`, it stands for $`x`. When that is a `T(copy=z)` itself, as in
`y = T(copy=T(copy=z))`, the inner copy is made and dies at once.
What $`e` reads to find the value still runs, and $`y` is left with no value. So is a `return` whose value no caller reads, since a cleanup
on its way always leaves another way.

*Definition: a result that is not read.* A declaration whose call gives its
result to a variable that dies at once is written `unreadOf y e`. The call
runs as a statement of its own, which destroys its result as it ends, and
$`y` is left with no value.
:::

```pins
MojoGrimoire.Core.unmadeOf 3816214148590925959

MojoGrimoire.Core.unreadOf 15446335122249885443

MojoGrimoire.Core.Expr.unmade? 15897649676412089720

MojoGrimoire.Core.Stmt.unmade? 16334720044097869362
```
