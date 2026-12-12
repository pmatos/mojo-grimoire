import VersoManual
import MojoGrimoire.Soundness.InitializerStore
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Changing scalar parameters during construction" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Soundness.ParamCells.overwrite
Suppose the store grows or stays the same size, and the only changes to existing cells replace scalars of ordinary parameters with scalars of the same type. Each parameter still denotes a complete value of its type. In particular a list keeps all its elements. A borrowed struct field retains its value because the entire struct cell stays intact.
:::

:::readable MojoGrimoire.Soundness.Overwrites.setReceiver
When two stores differ only by such changes and any new cells, installing the same receiver value at the same location in both preserves that relation. Each store receives the update if the location is in bounds.
:::

:::readable MojoGrimoire.Soundness.writeInitializerParam
Suppose all parameter names, including `self`, are distinct. Consider an assignment to an `Int` or `Bool` parameter passed by `mut`. At any smaller fuel, the right-hand side must supply a whole value of the parameter type on success, with only the store changes described above.

The assignment evaluates the expression before inspecting the destination. It writes the new scalar and destroys the value it found there. On success the bindings stay the same, and the assignment as a whole obeys the same restriction on store changes.
:::

```pins
MojoGrimoire.Soundness.ParamCells.overwrite 17012130404962888924

MojoGrimoire.Soundness.Overwrites.setReceiver 7282970011896848548

MojoGrimoire.Soundness.writeInitializerParam 15801376985394224754
```
