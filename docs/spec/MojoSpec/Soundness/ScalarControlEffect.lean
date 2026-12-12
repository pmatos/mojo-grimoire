import VersoManual
import MojoGrimoire.Soundness.ScalarControlEffect
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Executing joined branches and loop heads" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Soundness.ScalarWeaker.refl MojoGrimoire.Soundness.RunsScope.weaken MojoGrimoire.Soundness.ScalarChanges.congr
Each scalar frame satisfies its own initialization facts. A block which returns a stronger frame also satisfies a weaker description of the same outer bindings. Effects described by the same possible assignments are the same effects.
:::

:::readable MojoGrimoire.Soundness.scalarBranchEffects
Whichever branch the Boolean condition selects, its final frame satisfies the join of the two branches.
:::

:::readable MojoGrimoire.Soundness.scalarLoopOnce MojoGrimoire.Soundness.scalarLoopTwice
If the first validation of the loop leaves its incoming head unchanged, that head supports every later iteration. If validation visits the body again, the second execution starts from the joined head and reestablishes it. When every function is safe to call with less fuel, both cases preserve the outer scope at every fuel and available stack depth. Normal completion also requires a possible false test.
:::

```pins
MojoGrimoire.Soundness.ScalarWeaker.refl 9851531996678336573

MojoGrimoire.Soundness.RunsScope.weaken 1597843797679518813

MojoGrimoire.Soundness.ScalarChanges.congr 12713443825402289060

MojoGrimoire.Soundness.scalarBranchEffects 5451810541078610869

MojoGrimoire.Soundness.scalarLoopOnce 11543059903979448578

MojoGrimoire.Soundness.scalarLoopTwice 1322555100550692104
```
