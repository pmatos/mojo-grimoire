import VersoManual
import MojoGrimoire.Soundness.ScalarCleanup
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Function-exit cleanup of scalar locals" =>

:::moduleDocs (fingerprint := "18214784069294965048")
:::

Leaving a scalar function clears the roots of the variables it owns, its locals and its `var` parameters, and skips its `read` and `mut` parameters, whose cells keep their values, and its references bound with `ref`, which it does not own.

:::readable MojoGrimoire.Soundness.CleanupBindings MojoGrimoire.Soundness.Owners MojoGrimoire.Soundness.ScalarFrame.entry MojoGrimoire.Soundness.ScalarFrame.cleanupBindings MojoGrimoire.Soundness.ScalarFrame.owners MojoGrimoire.Soundness.CleanupBindings.borrowed MojoGrimoire.Soundness.CleanupBindings.clear (fingerprint := "12484679206854118793")
At function exit every binding is a reference bound with `ref`, which the function does not own, or at the root of a cell. When the function owns it, as it does its locals, the cell holds a blank or a complete value of a local, a scalar or a list of scalars; when it does not, the cell holds a whole value of its type, a scalar or a struct. Each binding of a scalar frame is a reference's or the binding at the root of the cell of a variable that is no reference, so the conditions hold in a scalar frame. Two bindings in the same cell, neither a reference, also agree on whether the function owns it: they are the same, or both `read` parameters, which the function does not own. The cells of the bindings the function does not own, other than references, then hold whole values of their types. Clearing the root of an owned binding preserves these conditions for every binding.
:::

:::readable MojoGrimoire.Soundness.ScalarValue.blank MojoGrimoire.Soundness.cleanupRoot (fingerprint := "2996068798491673797")
Cleanup skips a reference and a blank cell. For a complete value of a local it clears the cell before destroying the old value, which changes nothing. No cell outside those of the variables changes. The blank representation of either scalar type is the uninitialized slot.
:::

:::readable MojoGrimoire.Soundness.cleanupEach MojoGrimoire.Soundness.destroyOwnedBindings MojoGrimoire.Soundness.destroyOwnedScalar (fingerprint := "17937111806251640800")
Cleanup visits entries in the order supplied. At scope exit, it visits the owned variables in reverse environment order. At any fuel and stack depth, destruction from bindings satisfying the conditions above either stops early due to fuel exhaustion, stack exhaustion or an out-of-bounds index, or finishes. On success it changes only the cells of the locals and preserves those conditions.
:::
