import VersoManual
import MojoGrimoire.Soundness.ScalarCleanup
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Function-exit cleanup of scalar locals" =>

:::moduleDocs (fingerprint := "15855946017018783175")
:::

Leaving a scalar function clears the roots of the variables it owns, its locals and its `var` parameters, and skips its `read` and `mut` parameters, whose cells keep their scalars.

:::readable MojoGrimoire.Soundness.CleanupBindings MojoGrimoire.Soundness.Owners MojoGrimoire.Soundness.ScalarFrame.cleanupBindings MojoGrimoire.Soundness.ScalarFrame.owners MojoGrimoire.Soundness.CleanupBindings.borrowed MojoGrimoire.Soundness.CleanupBindings.clear (fingerprint := "18234840156378233529")
At function exit every binding, owned or not, is at the root of a cell that holds a blank or a complete value of a local, a scalar or a list of scalars, a scalar when the function does not own it, as in a scalar frame; and bindings in the same cell agree on whether the function owns it, as in a scalar frame, where each cell belongs to one variable. The cells of the bindings the function does not own then hold scalars of their types. Clearing the root of an owned binding preserves these conditions for every binding.
:::

:::readable MojoGrimoire.Soundness.ScalarValue.blank MojoGrimoire.Soundness.cleanupRoot (fingerprint := "5937170644249325657")
Cleanup skips a blank cell. For a complete value of a local it clears the cell before destroying the old value, which changes nothing. No cell outside those of the variables changes. The blank representation of either scalar type is the uninitialized slot.
:::

:::readable MojoGrimoire.Soundness.cleanupEach MojoGrimoire.Soundness.destroyOwnedBindings MojoGrimoire.Soundness.destroyOwnedScalar (fingerprint := "9856504174210847599")
Cleanup proceeds through the owned variables in reverse environment order. Starting from bindings that each designate a blank or a complete value of a local, as a scalar frame's do, destruction either finishes or stops early, for lack of fuel or stack or at an index out of bounds, at any fuel and stack depth, changes only the cells of the locals, and keeps those bindings so.
:::
