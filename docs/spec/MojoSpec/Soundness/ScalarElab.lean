import VersoManual
import MojoGrimoire.Soundness.ScalarElab
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Destruction in scalar expressions" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Soundness.opDrops_no_owned MojoGrimoire.Soundness.out_no_drops
When the context owns no slots, no operand contributes a drop, and an operation with no destruction to schedule keeps its syntax.
:::

:::readable MojoGrimoire.Soundness.split_no_owned
When the context owns no slots, an assignment has nothing to destroy before its store.
:::

```pins
MojoGrimoire.Soundness.opDrops_no_owned 5779639785221242840

MojoGrimoire.Soundness.out_no_drops 5260174190109376443

MojoGrimoire.Soundness.split_no_owned 16236112618434586308
```
