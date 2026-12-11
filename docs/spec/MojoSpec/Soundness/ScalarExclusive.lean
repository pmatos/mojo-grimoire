import VersoManual
import MojoGrimoire.Soundness.ScalarExclusive
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Validating the exclusivity of the `mut` arguments of a call" =>

:::moduleDocs
:::

Each variable a call passes `mut` is located at the variable it reaches, as a whole, so two of them clash exactly when they reach the same variable. The exclusivity of the call's arguments therefore holds only when the variables they reach are pairwise distinct: passing a reference and the variable it points into, or two references into one variable, to two `mut` parameters is rejected.

:::readable MojoGrimoire.Soundness.ScalarCheck.exclusiveGo MojoGrimoire.Soundness.ScalarCheck.exclusiveMut
The check of exclusivity, of variables passed `mut` after some already seen, succeeds only when the variables they reach are pairwise distinct and none of them is reached by one seen. So the check of the variables passed `mut` succeeds only when the variables they reach are pairwise distinct.
:::

```pins
MojoGrimoire.Soundness.ScalarCheck.exclusiveGo 13170329221224001710

MojoGrimoire.Soundness.ScalarCheck.exclusiveMut 744628597302617940
```
