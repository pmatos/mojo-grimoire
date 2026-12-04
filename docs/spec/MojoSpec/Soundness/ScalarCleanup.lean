import VersoManual
import MojoGrimoire.Soundness.ScalarCleanup
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Function-exit cleanup of scalar locals" =>

:::moduleDocs (fingerprint := "18034771313596089793")
:::

Leaving a scalar function clears the roots of the local variables it owns.

:::readable MojoGrimoire.Soundness.CleanupBindings MojoGrimoire.Soundness.ScalarFrame.cleanupBindings MojoGrimoire.Soundness.CleanupBindings.clear (fingerprint := "5569883002541366609")
At function exit every owned scalar binding designates a blank or a complete scalar. Clearing any allocated root preserves that condition for the other bindings.
:::

:::readable MojoGrimoire.Soundness.ScalarValue.blank MojoGrimoire.Soundness.cleanupRoot (fingerprint := "4700588299679158640")
Cleanup skips a blank cell. For a complete scalar it clears the cell before destroying the old value. No cell outside those of the variables changes. The blank representation of either scalar type is the uninitialized slot.
:::

:::readable MojoGrimoire.Soundness.cleanupEach MojoGrimoire.Soundness.destroyOwnedScalar (fingerprint := "5730284675187809360")
Cleanup proceeds through the owned variables in reverse environment order. Starting from a scalar frame, destruction either finishes or exhausts a budget at any fuel and stack depth, and it changes only the cells of the locals.
:::
