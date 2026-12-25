import VersoManual
import MojoGrimoire.Core.MadeCopies
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Core.MadeCopies` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Values made from another by keyword: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.copyMaker MojoGrimoire.Core.moveMaker MojoGrimoire.Core.isGiver MojoGrimoire.Core.isCopyMaker MojoGrimoire.Core.Expr.given
*Definition: the functions behind `T(copy=x)` and `T(move=x)`.* Each is a call of
a function that takes a value and returns it:

```
def F(var value: T) -> T:
    return value^
```

So `T(copy=x)` at the last use of $`x` moves $`x` into the function and out of it,
and an earlier one copies $`x`. As the argument of `len`, and as a value that a
conditional chooses, `T(copy=x)` gives $`x` with no move of its own (`isGiver`).
:::

:::readable MojoGrimoire.Core.Expr.copied? MojoGrimoire.Core.Expr.copySource MojoGrimoire.Core.Expr.uncopied
*Definition: a copy that is no value of its own.* Where nothing sees the function
that `T(copy=x)` calls, the expression stands for $`x` (`Expr.uncopied`). A place
that is copied stays a call, which gives the copy. In `T(copy=T(copy=x))` this holds
for both calls.
:::

:::readable MojoGrimoire.Core.makerText?
*Notation.* The call is written `T(copy=x)` or `T(move=x)`.
:::


```pins
MojoGrimoire.Core.copyMaker 334918755461290809

MojoGrimoire.Core.moveMaker 9777882514488068286

MojoGrimoire.Core.isGiver 4709182405967060614

MojoGrimoire.Core.isCopyMaker 1517981256467594556

MojoGrimoire.Core.Expr.given 13036044408094259424

MojoGrimoire.Core.Expr.copied? 12614435700580882183

MojoGrimoire.Core.Expr.copySource 1264513372776299839

MojoGrimoire.Core.Expr.uncopied 8787283297712423617

MojoGrimoire.Core.makerText? 2257761652822681948
```
