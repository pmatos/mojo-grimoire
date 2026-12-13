import VersoManual
import MojoGrimoire.Soundness.MixedCall
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Calling through mutable field arguments" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Soundness.evalCall_mixed
The nested calls in argument expressions can change the caller’s permitted fields. From the last argument’s store onward, only the mutable arguments of the outer call permit changes to existing cells. On return the temporary structs are still whole, so their cells can be released without changing the caller’s earlier cells. The result can be used or discarded.
:::

:::readable MojoGrimoire.Soundness.evalTypedMixed
Suppose each ordinary body satisfies its rule at smaller fuel and the explicit initializer calls in the expression meet their call rules. Then each expression in a borrowing frame runs at its type and respects the caller’s permissions, including when a later argument writes an earlier argument’s place.
:::

```pins
MojoGrimoire.Soundness.evalCall_mixed 4410821189064626978

MojoGrimoire.Soundness.evalTypedMixed 8492123490668978442
```
