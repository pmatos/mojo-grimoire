import VersoManual
import MojoGrimoire.Soundness.ScalarCleanup
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Function-exit cleanup of scalar locals" =>

:::moduleDocs (fingerprint := "13334079219162118496")
:::

Leaving a scalar function clears the roots of the variables it owns, its locals and its `var` parameters, and skips its `read` and `mut` parameters, whose cells keep their scalars.

:::readable MojoGrimoire.Soundness.CleanupBindings MojoGrimoire.Soundness.Owners MojoGrimoire.Soundness.ScalarFrame.cleanupBindings MojoGrimoire.Soundness.ScalarFrame.owners MojoGrimoire.Soundness.CleanupBindings.borrowed MojoGrimoire.Soundness.CleanupBindings.clear (fingerprint := "5370288588866109610")
At function exit every binding, owned or not, is at the root of a cell that holds a blank or a complete scalar, a complete one when the function does not own it, as in a scalar frame; and bindings in the same cell agree on whether the function owns it, as in a scalar frame, where each cell belongs to one variable. The cells of the bindings the function does not own then hold scalars of their types. Clearing the root of an owned binding preserves these conditions for every binding.
:::

:::readable MojoGrimoire.Soundness.ScalarValue.blank MojoGrimoire.Soundness.cleanupRoot (fingerprint := "5937170644249325657")
Cleanup skips a blank cell. For a complete scalar it clears the cell before destroying the old value. No cell outside those of the variables changes. The blank representation of either scalar type is the uninitialized slot.
:::

:::readable MojoGrimoire.Soundness.cleanupEach MojoGrimoire.Soundness.destroyOwnedBindings MojoGrimoire.Soundness.destroyOwnedScalar (fingerprint := "9856504174210847599")
Cleanup proceeds through the owned variables in reverse environment order. Starting from bindings that each designate a blank or a complete scalar, as a scalar frame's do, destruction either finishes or exhausts a budget at any fuel and stack depth, changes only the cells of the locals, and keeps those bindings so.
:::
