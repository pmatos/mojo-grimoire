import VersoManual
import MojoGrimoire.Soundness.InitializerStore
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Changing scalar parameters during construction" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Soundness.ParamCellsAt.overwrite
In a valid program, an overwrite leaves each parameter at a complete value of its type. A list retains all its elements. A borrow of a struct field keeps its type even when the field changes. With no field writes permitted, a borrowed struct field retains its exact value and the rule needs no validity assumption.
:::

:::readable MojoGrimoire.Soundness.Overwrites.setReceiver
When two stores differ only by scalar overwrites and any new cells, installing the same receiver value at the same location in both preserves that relation. Each store receives the update if the location is in bounds.
:::

:::readable MojoGrimoire.Soundness.writeInitializerParam
Suppose all parameter names, including `self`, are distinct. Consider an assignment to an `Int` or `Bool` parameter passed by `mut`. At any smaller fuel, the right-hand side must supply a whole value of the parameter type on success, with only the store changes described above.

The assignment evaluates the expression before inspecting the destination. It writes the new scalar and destroys the value it found there. On success the bindings stay the same, and the assignment as a whole obeys the same restriction on store changes.
:::

```pins
MojoGrimoire.Soundness.ParamCellsAt.overwrite 3413616211494543261

MojoGrimoire.Soundness.Overwrites.setReceiver 7282970011896848548

MojoGrimoire.Soundness.writeInitializerParam 15801376985394224754
```
