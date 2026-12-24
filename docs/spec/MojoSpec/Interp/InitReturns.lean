import VersoManual
import MojoGrimoire.Interp.InitReturns
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Interp.InitReturns: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Interp.exprReads MojoGrimoire.Interp.placeReads MojoGrimoire.Interp.readsAny MojoGrimoire.Interp.aliasesSelf MojoGrimoire.Interp.withAlias MojoGrimoire.Interp.initStore MojoGrimoire.Interp.initBody MojoGrimoire.Interp.initReturns
*Rule: an initializer's returns.* In an initializer, `return e` initializes
`self` with the value of $`e`. When $`e` reads `self`, directly or through
a reference that a `ref` binding aliases it with, $`e` is evaluated first,
so that it sees the value `self` held, and the old value of `self` is then
destroyed before $`e`'s value becomes `self`; otherwise the old value of
`self` is destroyed first, and then $`e` is evaluated. A bare `return`
leaves `self` as it is. Execution runs the initializer's body with each
such `return` made so.
:::

```pins
MojoGrimoire.Interp.exprReads 12076707384647537151

MojoGrimoire.Interp.placeReads 554245609884433782

MojoGrimoire.Interp.readsAny 10226923949572923717

MojoGrimoire.Interp.aliasesSelf 3220960680334672516

MojoGrimoire.Interp.withAlias 10940032791314979786

MojoGrimoire.Interp.initStore 1185054837451533738

MojoGrimoire.Interp.initBody 3119434447164599529

MojoGrimoire.Interp.initReturns 15461342034378033787
```
