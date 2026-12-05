import VersoManual
import MojoGrimoire.Soundness.ScalarCleanup
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Function-exit cleanup of scalar locals" =>

:::moduleDocs (fingerprint := "4416910630982838972")
:::

Leaving a scalar function clears the roots of the variables it owns, its locals and its `var` parameters, and skips its `read` parameters.

:::readable MojoGrimoire.Soundness.CleanupBindings MojoGrimoire.Soundness.ScalarFrame.cleanupBindings MojoGrimoire.Soundness.CleanupBindings.clear (fingerprint := "7743063299113930413")
At function exit every binding, owned or not, is at the root of a cell that holds a blank or a complete scalar, as in a scalar frame. Clearing any allocated root preserves that condition for the other bindings.
:::

:::readable MojoGrimoire.Soundness.ScalarValue.blank MojoGrimoire.Soundness.cleanupRoot (fingerprint := "14031941516031849853")
Cleanup skips a blank cell. For a complete scalar it clears the cell before destroying the old value. No cell outside those of the variables changes. The blank representation of either scalar type is the uninitialized slot.
:::

:::readable MojoGrimoire.Soundness.cleanupEach MojoGrimoire.Soundness.destroyOwnedBindings MojoGrimoire.Soundness.destroyOwnedScalar (fingerprint := "6615659074945662420")
Cleanup proceeds through the owned variables in reverse environment order. Starting from bindings that each designate a blank or a complete scalar, as a scalar frame's do, destruction either finishes or exhausts a budget at any fuel and stack depth, and it changes only the cells of the locals.
:::
